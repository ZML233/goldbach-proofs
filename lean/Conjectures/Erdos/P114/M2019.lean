import Conjectures.Erdos.P114.M1436
import Conjectures.Erdos.P114.M1414
import Conjectures.Erdos.P114.M1394
section
open Inclusion
namespace EHP.QuarticCertificates.S1P024To032
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 24 32) 60
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17351114) 24) (Dyadic.ofIntWithPrec (-16222300) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 43811272 24) (Dyadic.ofIntWithPrec 48913161 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9109765 24) (Dyadic.ofIntWithPrec 12210012 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-47295336) 24) (Dyadic.ofIntWithPrec (-45309917) 24)), (.singleton 0)⟩
  F := (5911917 / 2097152)
  G := (11806161 / 16777216)
  gamma := (10619589 / 16777216)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel
end EHP.QuarticCertificates.S1P024To032
end
section
open Inclusion
namespace EHP.QuarticCertificates.S1P024To032
def rectangle000 : GridRectangle := ⟨112, 128, 64, 80⟩
def rectangle001 : GridRectangle := ⟨128, 144, 64, 80⟩
def rectangle002 : GridRectangle := ⟨80, 88, 112, 128⟩
def rectangle003 : GridRectangle := ⟨168, 176, 112, 128⟩
def rectangle004 : GridRectangle := ⟨120, 128, 56, 64⟩
def rectangle005 : GridRectangle := ⟨88, 96, 88, 96⟩
def rectangle006 : GridRectangle := ⟨72, 80, 120, 128⟩
def rectangle007 : GridRectangle := ⟨80, 88, 104, 112⟩
def rectangle008 : GridRectangle := ⟨88, 96, 96, 104⟩
def rectangle009 : GridRectangle := ⟨88, 96, 104, 112⟩
def rectangle010 : GridRectangle := ⟨88, 96, 112, 120⟩
def rectangle011 : GridRectangle := ⟨88, 96, 120, 128⟩
def rectangle012 : GridRectangle := ⟨96, 104, 72, 80⟩
def rectangle013 : GridRectangle := ⟨104, 112, 64, 72⟩
def rectangle014 : GridRectangle := ⟨104, 112, 72, 80⟩
def rectangle015 : GridRectangle := ⟨96, 104, 80, 88⟩
def rectangle016 : GridRectangle := ⟨96, 104, 88, 96⟩
def rectangle017 : GridRectangle := ⟨104, 112, 80, 88⟩
def rectangle018 : GridRectangle := ⟨104, 112, 88, 96⟩
def rectangle019 : GridRectangle := ⟨112, 120, 80, 88⟩
def rectangle020 : GridRectangle := ⟨112, 120, 88, 96⟩
def rectangle021 : GridRectangle := ⟨120, 128, 80, 88⟩
def rectangle022 : GridRectangle := ⟨120, 128, 88, 96⟩
def rectangle023 : GridRectangle := ⟨96, 104, 96, 104⟩
def rectangle024 : GridRectangle := ⟨96, 104, 104, 112⟩
def rectangle025 : GridRectangle := ⟨104, 112, 96, 104⟩
def rectangle026 : GridRectangle := ⟨96, 104, 112, 120⟩
def rectangle027 : GridRectangle := ⟨112, 120, 96, 104⟩
def rectangle028 : GridRectangle := ⟨120, 128, 96, 104⟩
def rectangle029 : GridRectangle := ⟨72, 80, 128, 136⟩
def rectangle030 : GridRectangle := ⟨80, 88, 128, 136⟩
def rectangle031 : GridRectangle := ⟨88, 96, 128, 136⟩
def rectangle032 : GridRectangle := ⟨112, 120, 168, 176⟩
def rectangle033 : GridRectangle := ⟨120, 128, 168, 176⟩
def rectangle034 : GridRectangle := ⟨112, 120, 176, 184⟩
def rectangle035 : GridRectangle := ⟨120, 128, 176, 184⟩
def rectangle036 : GridRectangle := ⟨128, 136, 56, 64⟩
def rectangle037 : GridRectangle := ⟨128, 136, 80, 88⟩
def rectangle038 : GridRectangle := ⟨128, 136, 88, 96⟩
def rectangle039 : GridRectangle := ⟨136, 144, 80, 88⟩
def rectangle040 : GridRectangle := ⟨136, 144, 88, 96⟩
def rectangle041 : GridRectangle := ⟨144, 152, 64, 72⟩
def rectangle042 : GridRectangle := ⟨144, 152, 72, 80⟩
def rectangle043 : GridRectangle := ⟨152, 160, 72, 80⟩
def rectangle044 : GridRectangle := ⟨144, 152, 80, 88⟩
def rectangle045 : GridRectangle := ⟨144, 152, 88, 96⟩
def rectangle046 : GridRectangle := ⟨152, 160, 80, 88⟩
def rectangle047 : GridRectangle := ⟨152, 160, 88, 96⟩
def rectangle048 : GridRectangle := ⟨128, 136, 96, 104⟩
def rectangle049 : GridRectangle := ⟨136, 144, 96, 104⟩
def rectangle050 : GridRectangle := ⟨144, 152, 96, 104⟩
def rectangle051 : GridRectangle := ⟨152, 160, 96, 104⟩
def rectangle052 : GridRectangle := ⟨152, 160, 104, 112⟩
def rectangle053 : GridRectangle := ⟨152, 160, 112, 120⟩
def rectangle054 : GridRectangle := ⟨160, 168, 88, 96⟩
def rectangle055 : GridRectangle := ⟨160, 168, 96, 104⟩
def rectangle056 : GridRectangle := ⟨160, 168, 104, 112⟩
def rectangle057 : GridRectangle := ⟨168, 176, 104, 112⟩
def rectangle058 : GridRectangle := ⟨160, 168, 112, 120⟩
def rectangle059 : GridRectangle := ⟨160, 168, 120, 128⟩
def rectangle060 : GridRectangle := ⟨176, 184, 120, 128⟩
def rectangle061 : GridRectangle := ⟨128, 136, 168, 176⟩
def rectangle062 : GridRectangle := ⟨136, 144, 168, 176⟩
def rectangle063 : GridRectangle := ⟨128, 136, 176, 184⟩
def rectangle064 : GridRectangle := ⟨136, 144, 176, 184⟩
def rectangle065 : GridRectangle := ⟨160, 168, 128, 136⟩
def rectangle066 : GridRectangle := ⟨168, 176, 128, 136⟩
def rectangle067 : GridRectangle := ⟨176, 184, 128, 136⟩
def rectangle068 : GridRectangle := ⟨92, 96, 80, 88⟩
def rectangle069 : GridRectangle := ⟨76, 80, 104, 112⟩
def rectangle070 : GridRectangle := ⟨68, 72, 120, 128⟩
def rectangle071 : GridRectangle := ⟨72, 76, 112, 120⟩
def rectangle072 : GridRectangle := ⟨76, 80, 112, 120⟩
def rectangle073 : GridRectangle := ⟨84, 88, 96, 104⟩
def rectangle074 : GridRectangle := ⟨104, 108, 104, 112⟩
def rectangle075 : GridRectangle := ⟨108, 112, 104, 112⟩
def rectangle076 : GridRectangle := ⟨96, 100, 120, 128⟩
def rectangle077 : GridRectangle := ⟨100, 104, 120, 128⟩
def rectangle078 : GridRectangle := ⟨104, 108, 112, 120⟩
def rectangle079 : GridRectangle := ⟨108, 112, 112, 120⟩
def rectangle080 : GridRectangle := ⟨104, 108, 120, 128⟩
def rectangle081 : GridRectangle := ⟨112, 116, 104, 112⟩
def rectangle082 : GridRectangle := ⟨68, 72, 128, 136⟩
def rectangle083 : GridRectangle := ⟨80, 84, 136, 144⟩
def rectangle084 : GridRectangle := ⟨84, 88, 136, 144⟩
def rectangle085 : GridRectangle := ⟨88, 92, 136, 144⟩
def rectangle086 : GridRectangle := ⟨96, 100, 128, 136⟩
def rectangle087 : GridRectangle := ⟨100, 104, 128, 136⟩
def rectangle088 : GridRectangle := ⟨104, 108, 168, 176⟩
def rectangle089 : GridRectangle := ⟨108, 112, 168, 176⟩
def rectangle090 : GridRectangle := ⟨108, 112, 176, 184⟩
def rectangle091 : GridRectangle := ⟨112, 116, 160, 168⟩
def rectangle092 : GridRectangle := ⟨116, 120, 160, 168⟩
def rectangle093 : GridRectangle := ⟨120, 124, 160, 168⟩
def rectangle094 : GridRectangle := ⟨124, 128, 160, 168⟩
def rectangle095 : GridRectangle := ⟨140, 144, 104, 112⟩
def rectangle096 : GridRectangle := ⟨144, 148, 104, 112⟩
def rectangle097 : GridRectangle := ⟨148, 152, 104, 112⟩
def rectangle098 : GridRectangle := ⟨144, 148, 112, 120⟩
def rectangle099 : GridRectangle := ⟨148, 152, 112, 120⟩
def rectangle100 : GridRectangle := ⟨148, 152, 120, 128⟩
def rectangle101 : GridRectangle := ⟨152, 156, 120, 128⟩
def rectangle102 : GridRectangle := ⟨156, 160, 120, 128⟩
def rectangle103 : GridRectangle := ⟨160, 164, 80, 88⟩
def rectangle104 : GridRectangle := ⟨168, 172, 96, 104⟩
def rectangle105 : GridRectangle := ⟨176, 180, 104, 112⟩
def rectangle106 : GridRectangle := ⟨176, 180, 112, 120⟩
def rectangle107 : GridRectangle := ⟨180, 184, 112, 120⟩
def rectangle108 : GridRectangle := ⟨184, 188, 120, 128⟩
def rectangle109 : GridRectangle := ⟨152, 156, 128, 136⟩
def rectangle110 : GridRectangle := ⟨156, 160, 128, 136⟩
def rectangle111 : GridRectangle := ⟨128, 132, 160, 168⟩
def rectangle112 : GridRectangle := ⟨132, 136, 160, 168⟩
def rectangle113 : GridRectangle := ⟨136, 140, 160, 168⟩
def rectangle114 : GridRectangle := ⟨140, 144, 160, 168⟩
def rectangle115 : GridRectangle := ⟨144, 148, 168, 176⟩
def rectangle116 : GridRectangle := ⟨148, 152, 168, 176⟩
def rectangle117 : GridRectangle := ⟨144, 148, 176, 184⟩
def rectangle118 : GridRectangle := ⟨164, 168, 136, 144⟩
def rectangle119 : GridRectangle := ⟨168, 172, 136, 144⟩
def rectangle120 : GridRectangle := ⟨172, 176, 136, 144⟩
def rectangle121 : GridRectangle := ⟨184, 188, 128, 136⟩
def rectangle122 : GridRectangle := ⟨112, 116, 60, 64⟩
def rectangle123 : GridRectangle := ⟨116, 120, 60, 64⟩
def rectangle124 : GridRectangle := ⟨92, 96, 76, 80⟩
def rectangle125 : GridRectangle := ⟨84, 88, 88, 92⟩
def rectangle126 : GridRectangle := ⟨84, 88, 92, 96⟩
def rectangle127 : GridRectangle := ⟨88, 92, 84, 88⟩
def rectangle128 : GridRectangle := ⟨72, 76, 108, 112⟩
def rectangle129 : GridRectangle := ⟨68, 72, 116, 120⟩
def rectangle130 : GridRectangle := ⟨80, 84, 96, 100⟩
def rectangle131 : GridRectangle := ⟨80, 84, 100, 104⟩
def rectangle132 : GridRectangle := ⟨100, 104, 68, 72⟩
def rectangle133 : GridRectangle := ⟨108, 112, 120, 124⟩
def rectangle134 : GridRectangle := ⟨108, 112, 124, 128⟩
def rectangle135 : GridRectangle := ⟨116, 120, 104, 108⟩
def rectangle136 : GridRectangle := ⟨116, 120, 108, 112⟩
def rectangle137 : GridRectangle := ⟨120, 124, 104, 108⟩
def rectangle138 : GridRectangle := ⟨120, 124, 108, 112⟩
def rectangle139 : GridRectangle := ⟨124, 128, 104, 108⟩
def rectangle140 : GridRectangle := ⟨124, 128, 108, 112⟩
def rectangle141 : GridRectangle := ⟨112, 116, 112, 116⟩
def rectangle142 : GridRectangle := ⟨112, 116, 116, 120⟩
def rectangle143 : GridRectangle := ⟨116, 120, 112, 116⟩
def rectangle144 : GridRectangle := ⟨112, 116, 120, 124⟩
def rectangle145 : GridRectangle := ⟨72, 76, 136, 140⟩
def rectangle146 : GridRectangle := ⟨76, 80, 136, 140⟩
def rectangle147 : GridRectangle := ⟨76, 80, 140, 144⟩
def rectangle148 : GridRectangle := ⟨92, 96, 136, 140⟩
def rectangle149 : GridRectangle := ⟨92, 96, 140, 144⟩
def rectangle150 : GridRectangle := ⟨96, 100, 136, 140⟩
def rectangle151 : GridRectangle := ⟨104, 108, 128, 132⟩
def rectangle152 : GridRectangle := ⟨104, 108, 132, 136⟩
def rectangle153 : GridRectangle := ⟨108, 112, 128, 132⟩
def rectangle154 : GridRectangle := ⟨112, 116, 156, 160⟩
def rectangle155 : GridRectangle := ⟨116, 120, 156, 160⟩
def rectangle156 : GridRectangle := ⟨120, 124, 152, 156⟩
def rectangle157 : GridRectangle := ⟨120, 124, 156, 160⟩
def rectangle158 : GridRectangle := ⟨124, 128, 152, 156⟩
def rectangle159 : GridRectangle := ⟨124, 128, 156, 160⟩
def rectangle160 : GridRectangle := ⟨100, 104, 164, 168⟩
def rectangle161 : GridRectangle := ⟨100, 104, 168, 172⟩
def rectangle162 : GridRectangle := ⟨100, 104, 172, 176⟩
def rectangle163 : GridRectangle := ⟨104, 108, 164, 168⟩
def rectangle164 : GridRectangle := ⟨108, 112, 160, 164⟩
def rectangle165 : GridRectangle := ⟨108, 112, 164, 168⟩
def rectangle166 : GridRectangle := ⟨104, 108, 176, 180⟩
def rectangle167 : GridRectangle := ⟨116, 120, 184, 188⟩
def rectangle168 : GridRectangle := ⟨120, 124, 184, 188⟩
def rectangle169 : GridRectangle := ⟨124, 128, 184, 188⟩
def rectangle170 : GridRectangle := ⟨136, 140, 60, 64⟩
def rectangle171 : GridRectangle := ⟨140, 144, 60, 64⟩
def rectangle172 : GridRectangle := ⟨152, 156, 68, 72⟩
def rectangle173 : GridRectangle := ⟨128, 132, 104, 108⟩
def rectangle174 : GridRectangle := ⟨128, 132, 108, 112⟩
def rectangle175 : GridRectangle := ⟨132, 136, 104, 108⟩
def rectangle176 : GridRectangle := ⟨132, 136, 108, 112⟩
def rectangle177 : GridRectangle := ⟨136, 140, 104, 108⟩
def rectangle178 : GridRectangle := ⟨136, 140, 108, 112⟩
def rectangle179 : GridRectangle := ⟨136, 140, 112, 116⟩
def rectangle180 : GridRectangle := ⟨140, 144, 112, 116⟩
def rectangle181 : GridRectangle := ⟨140, 144, 116, 120⟩
def rectangle182 : GridRectangle := ⟨140, 144, 120, 124⟩
def rectangle183 : GridRectangle := ⟨144, 148, 120, 124⟩
def rectangle184 : GridRectangle := ⟨144, 148, 124, 128⟩
def rectangle185 : GridRectangle := ⟨160, 164, 76, 80⟩
def rectangle186 : GridRectangle := ⟨164, 168, 84, 88⟩
def rectangle187 : GridRectangle := ⟨168, 172, 88, 92⟩
def rectangle188 : GridRectangle := ⟨168, 172, 92, 96⟩
def rectangle189 : GridRectangle := ⟨172, 176, 96, 100⟩
def rectangle190 : GridRectangle := ⟨172, 176, 100, 104⟩
def rectangle191 : GridRectangle := ⟨180, 184, 108, 112⟩
def rectangle192 : GridRectangle := ⟨184, 188, 116, 120⟩
def rectangle193 : GridRectangle := ⟨128, 132, 152, 156⟩
def rectangle194 : GridRectangle := ⟨128, 132, 156, 160⟩
def rectangle195 : GridRectangle := ⟨132, 136, 152, 156⟩
def rectangle196 : GridRectangle := ⟨132, 136, 156, 160⟩
def rectangle197 : GridRectangle := ⟨136, 140, 156, 160⟩
def rectangle198 : GridRectangle := ⟨140, 144, 156, 160⟩
def rectangle199 : GridRectangle := ⟨144, 148, 128, 132⟩
def rectangle200 : GridRectangle := ⟨148, 152, 128, 132⟩
def rectangle201 : GridRectangle := ⟨148, 152, 132, 136⟩
def rectangle202 : GridRectangle := ⟨156, 160, 136, 140⟩
def rectangle203 : GridRectangle := ⟨128, 132, 184, 188⟩
def rectangle204 : GridRectangle := ⟨132, 136, 184, 188⟩
def rectangle205 : GridRectangle := ⟨136, 140, 184, 188⟩
def rectangle206 : GridRectangle := ⟨144, 148, 160, 164⟩
def rectangle207 : GridRectangle := ⟨144, 148, 164, 168⟩
def rectangle208 : GridRectangle := ⟨148, 152, 164, 168⟩
def rectangle209 : GridRectangle := ⟨152, 156, 164, 168⟩
def rectangle210 : GridRectangle := ⟨152, 156, 168, 172⟩
def rectangle211 : GridRectangle := ⟨152, 156, 172, 176⟩
def rectangle212 : GridRectangle := ⟨148, 152, 176, 180⟩
def rectangle213 : GridRectangle := ⟨160, 164, 136, 140⟩
def rectangle214 : GridRectangle := ⟨160, 164, 140, 144⟩

def lit (k₀ k₁ j₀ j₁ : ℕ) : Bool :=
  witnessRectangleCheck TrigTable.entry 4 k₀ k₁ j₀ j₁ input.F input.G input.E input.J input.C input.Z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block0 : ((((((lit 68 72 116 120 = true ∧ lit 68 72 120 128 = true) ∧ (lit 68 72 128 136 = true ∧ lit 72 76 108 112 = true)) ∧ ((lit 72 76 112 120 = true ∧ lit 72 76 136 140 = true) ∧ (lit 72 80 120 128 = true ∧ lit 72 80 128 136 = true))) ∧ (((lit 76 80 104 112 = true ∧ lit 76 80 112 120 = true) ∧ (lit 76 80 136 140 = true ∧ lit 76 80 140 144 = true)) ∧ ((lit 80 84 96 100 = true ∧ lit 80 84 100 104 = true) ∧ (lit 80 84 136 144 = true ∧ lit 80 88 104 112 = true)))) ∧ ((((lit 80 88 112 128 = true ∧ lit 80 88 128 136 = true) ∧ (lit 84 88 88 92 = true ∧ lit 84 88 92 96 = true)) ∧ ((lit 84 88 96 104 = true ∧ lit 84 88 136 144 = true) ∧ (lit 88 92 84 88 = true ∧ lit 88 92 136 144 = true))) ∧ (((lit 88 96 88 96 = true ∧ lit 88 96 96 104 = true) ∧ (lit 88 96 104 112 = true ∧ lit 88 96 112 120 = true)) ∧ ((lit 88 96 120 128 = true ∧ lit 88 96 128 136 = true) ∧ (lit 92 96 76 80 = true ∧ lit 92 96 80 88 = true))))) ∧ (((((lit 92 96 136 140 = true ∧ lit 92 96 140 144 = true) ∧ (lit 96 100 120 128 = true ∧ lit 96 100 128 136 = true)) ∧ ((lit 96 100 136 140 = true ∧ lit 96 104 72 80 = true) ∧ (lit 96 104 80 88 = true ∧ lit 96 104 88 96 = true))) ∧ (((lit 96 104 96 104 = true ∧ lit 96 104 104 112 = true) ∧ (lit 96 104 112 120 = true ∧ lit 100 104 68 72 = true)) ∧ ((lit 100 104 120 128 = true ∧ lit 100 104 128 136 = true) ∧ (lit 100 104 164 168 = true ∧ lit 100 104 168 172 = true)))) ∧ ((((lit 100 104 172 176 = true ∧ lit 104 108 104 112 = true) ∧ (lit 104 108 112 120 = true ∧ lit 104 108 120 128 = true)) ∧ ((lit 104 108 128 132 = true ∧ lit 104 108 132 136 = true) ∧ (lit 104 108 164 168 = true ∧ lit 104 108 168 176 = true))) ∧ (((lit 104 108 176 180 = true ∧ lit 104 112 64 72 = true) ∧ (lit 104 112 72 80 = true ∧ lit 104 112 80 88 = true)) ∧ ((lit 104 112 88 96 = true ∧ lit 104 112 96 104 = true) ∧ (lit 108 112 104 112 = true ∧ lit 108 112 112 120 = true)))))) := by
  decide +kernel
theorem checked129 : quarticRectangleCheck TrigTable.entry input rectangle129 = true := block0.1.1.1.1.1.1
theorem checked070 : quarticRectangleCheck TrigTable.entry input rectangle070 = true := block0.1.1.1.1.1.2
theorem checked082 : quarticRectangleCheck TrigTable.entry input rectangle082 = true := block0.1.1.1.1.2.1
theorem checked128 : quarticRectangleCheck TrigTable.entry input rectangle128 = true := block0.1.1.1.1.2.2
theorem checked071 : quarticRectangleCheck TrigTable.entry input rectangle071 = true := block0.1.1.1.2.1.1
theorem checked145 : quarticRectangleCheck TrigTable.entry input rectangle145 = true := block0.1.1.1.2.1.2
theorem checked006 : quarticRectangleCheck TrigTable.entry input rectangle006 = true := block0.1.1.1.2.2.1
theorem checked029 : quarticRectangleCheck TrigTable.entry input rectangle029 = true := block0.1.1.1.2.2.2
theorem checked069 : quarticRectangleCheck TrigTable.entry input rectangle069 = true := block0.1.1.2.1.1.1
theorem checked072 : quarticRectangleCheck TrigTable.entry input rectangle072 = true := block0.1.1.2.1.1.2
theorem checked146 : quarticRectangleCheck TrigTable.entry input rectangle146 = true := block0.1.1.2.1.2.1
theorem checked147 : quarticRectangleCheck TrigTable.entry input rectangle147 = true := block0.1.1.2.1.2.2
theorem checked130 : quarticRectangleCheck TrigTable.entry input rectangle130 = true := block0.1.1.2.2.1.1
theorem checked131 : quarticRectangleCheck TrigTable.entry input rectangle131 = true := block0.1.1.2.2.1.2
theorem checked083 : quarticRectangleCheck TrigTable.entry input rectangle083 = true := block0.1.1.2.2.2.1
theorem checked007 : quarticRectangleCheck TrigTable.entry input rectangle007 = true := block0.1.1.2.2.2.2
theorem checked002 : quarticRectangleCheck TrigTable.entry input rectangle002 = true := block0.1.2.1.1.1.1
theorem checked030 : quarticRectangleCheck TrigTable.entry input rectangle030 = true := block0.1.2.1.1.1.2
theorem checked125 : quarticRectangleCheck TrigTable.entry input rectangle125 = true := block0.1.2.1.1.2.1
theorem checked126 : quarticRectangleCheck TrigTable.entry input rectangle126 = true := block0.1.2.1.1.2.2
theorem checked073 : quarticRectangleCheck TrigTable.entry input rectangle073 = true := block0.1.2.1.2.1.1
theorem checked084 : quarticRectangleCheck TrigTable.entry input rectangle084 = true := block0.1.2.1.2.1.2
theorem checked127 : quarticRectangleCheck TrigTable.entry input rectangle127 = true := block0.1.2.1.2.2.1
theorem checked085 : quarticRectangleCheck TrigTable.entry input rectangle085 = true := block0.1.2.1.2.2.2
theorem checked005 : quarticRectangleCheck TrigTable.entry input rectangle005 = true := block0.1.2.2.1.1.1
theorem checked008 : quarticRectangleCheck TrigTable.entry input rectangle008 = true := block0.1.2.2.1.1.2
theorem checked009 : quarticRectangleCheck TrigTable.entry input rectangle009 = true := block0.1.2.2.1.2.1
theorem checked010 : quarticRectangleCheck TrigTable.entry input rectangle010 = true := block0.1.2.2.1.2.2
theorem checked011 : quarticRectangleCheck TrigTable.entry input rectangle011 = true := block0.1.2.2.2.1.1
theorem checked031 : quarticRectangleCheck TrigTable.entry input rectangle031 = true := block0.1.2.2.2.1.2
theorem checked124 : quarticRectangleCheck TrigTable.entry input rectangle124 = true := block0.1.2.2.2.2.1
theorem checked068 : quarticRectangleCheck TrigTable.entry input rectangle068 = true := block0.1.2.2.2.2.2
theorem checked148 : quarticRectangleCheck TrigTable.entry input rectangle148 = true := block0.2.1.1.1.1.1
theorem checked149 : quarticRectangleCheck TrigTable.entry input rectangle149 = true := block0.2.1.1.1.1.2
theorem checked076 : quarticRectangleCheck TrigTable.entry input rectangle076 = true := block0.2.1.1.1.2.1
theorem checked086 : quarticRectangleCheck TrigTable.entry input rectangle086 = true := block0.2.1.1.1.2.2
theorem checked150 : quarticRectangleCheck TrigTable.entry input rectangle150 = true := block0.2.1.1.2.1.1
theorem checked012 : quarticRectangleCheck TrigTable.entry input rectangle012 = true := block0.2.1.1.2.1.2
theorem checked015 : quarticRectangleCheck TrigTable.entry input rectangle015 = true := block0.2.1.1.2.2.1
theorem checked016 : quarticRectangleCheck TrigTable.entry input rectangle016 = true := block0.2.1.1.2.2.2
theorem checked023 : quarticRectangleCheck TrigTable.entry input rectangle023 = true := block0.2.1.2.1.1.1
theorem checked024 : quarticRectangleCheck TrigTable.entry input rectangle024 = true := block0.2.1.2.1.1.2
theorem checked026 : quarticRectangleCheck TrigTable.entry input rectangle026 = true := block0.2.1.2.1.2.1
theorem checked132 : quarticRectangleCheck TrigTable.entry input rectangle132 = true := block0.2.1.2.1.2.2
theorem checked077 : quarticRectangleCheck TrigTable.entry input rectangle077 = true := block0.2.1.2.2.1.1
theorem checked087 : quarticRectangleCheck TrigTable.entry input rectangle087 = true := block0.2.1.2.2.1.2
theorem checked160 : quarticRectangleCheck TrigTable.entry input rectangle160 = true := block0.2.1.2.2.2.1
theorem checked161 : quarticRectangleCheck TrigTable.entry input rectangle161 = true := block0.2.1.2.2.2.2
theorem checked162 : quarticRectangleCheck TrigTable.entry input rectangle162 = true := block0.2.2.1.1.1.1
theorem checked074 : quarticRectangleCheck TrigTable.entry input rectangle074 = true := block0.2.2.1.1.1.2
theorem checked078 : quarticRectangleCheck TrigTable.entry input rectangle078 = true := block0.2.2.1.1.2.1
theorem checked080 : quarticRectangleCheck TrigTable.entry input rectangle080 = true := block0.2.2.1.1.2.2
theorem checked151 : quarticRectangleCheck TrigTable.entry input rectangle151 = true := block0.2.2.1.2.1.1
theorem checked152 : quarticRectangleCheck TrigTable.entry input rectangle152 = true := block0.2.2.1.2.1.2
theorem checked163 : quarticRectangleCheck TrigTable.entry input rectangle163 = true := block0.2.2.1.2.2.1
theorem checked088 : quarticRectangleCheck TrigTable.entry input rectangle088 = true := block0.2.2.1.2.2.2
theorem checked166 : quarticRectangleCheck TrigTable.entry input rectangle166 = true := block0.2.2.2.1.1.1
theorem checked013 : quarticRectangleCheck TrigTable.entry input rectangle013 = true := block0.2.2.2.1.1.2
theorem checked014 : quarticRectangleCheck TrigTable.entry input rectangle014 = true := block0.2.2.2.1.2.1
theorem checked017 : quarticRectangleCheck TrigTable.entry input rectangle017 = true := block0.2.2.2.1.2.2
theorem checked018 : quarticRectangleCheck TrigTable.entry input rectangle018 = true := block0.2.2.2.2.1.1
theorem checked025 : quarticRectangleCheck TrigTable.entry input rectangle025 = true := block0.2.2.2.2.1.2
theorem checked075 : quarticRectangleCheck TrigTable.entry input rectangle075 = true := block0.2.2.2.2.2.1
theorem checked079 : quarticRectangleCheck TrigTable.entry input rectangle079 = true := block0.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block64 : ((((((lit 108 112 120 124 = true ∧ lit 108 112 124 128 = true) ∧ (lit 108 112 128 132 = true ∧ lit 108 112 160 164 = true)) ∧ ((lit 108 112 164 168 = true ∧ lit 108 112 168 176 = true) ∧ (lit 108 112 176 184 = true ∧ lit 112 116 60 64 = true))) ∧ (((lit 112 116 104 112 = true ∧ lit 112 116 112 116 = true) ∧ (lit 112 116 116 120 = true ∧ lit 112 116 120 124 = true)) ∧ ((lit 112 116 156 160 = true ∧ lit 112 116 160 168 = true) ∧ (lit 112 120 80 88 = true ∧ lit 112 120 88 96 = true)))) ∧ ((((lit 112 120 96 104 = true ∧ lit 112 120 168 176 = true) ∧ (lit 112 120 176 184 = true ∧ lit 112 128 64 80 = true)) ∧ ((lit 116 120 60 64 = true ∧ lit 116 120 104 108 = true) ∧ (lit 116 120 108 112 = true ∧ lit 116 120 112 116 = true))) ∧ (((lit 116 120 156 160 = true ∧ lit 116 120 160 168 = true) ∧ (lit 116 120 184 188 = true ∧ lit 120 124 104 108 = true)) ∧ ((lit 120 124 108 112 = true ∧ lit 120 124 152 156 = true) ∧ (lit 120 124 156 160 = true ∧ lit 120 124 160 168 = true))))) ∧ (((((lit 120 124 184 188 = true ∧ lit 120 128 56 64 = true) ∧ (lit 120 128 80 88 = true ∧ lit 120 128 88 96 = true)) ∧ ((lit 120 128 96 104 = true ∧ lit 120 128 168 176 = true) ∧ (lit 120 128 176 184 = true ∧ lit 124 128 104 108 = true))) ∧ (((lit 124 128 108 112 = true ∧ lit 124 128 152 156 = true) ∧ (lit 124 128 156 160 = true ∧ lit 124 128 160 168 = true)) ∧ ((lit 124 128 184 188 = true ∧ lit 128 132 104 108 = true) ∧ (lit 128 132 108 112 = true ∧ lit 128 132 152 156 = true)))) ∧ ((((lit 128 132 156 160 = true ∧ lit 128 132 160 168 = true) ∧ (lit 128 132 184 188 = true ∧ lit 128 136 56 64 = true)) ∧ ((lit 128 136 80 88 = true ∧ lit 128 136 88 96 = true) ∧ (lit 128 136 96 104 = true ∧ lit 128 136 168 176 = true))) ∧ (((lit 128 136 176 184 = true ∧ lit 128 144 64 80 = true) ∧ (lit 132 136 104 108 = true ∧ lit 132 136 108 112 = true)) ∧ ((lit 132 136 152 156 = true ∧ lit 132 136 156 160 = true) ∧ (lit 132 136 160 168 = true ∧ lit 132 136 184 188 = true)))))) := by
  decide +kernel
theorem checked133 : quarticRectangleCheck TrigTable.entry input rectangle133 = true := block64.1.1.1.1.1.1
theorem checked134 : quarticRectangleCheck TrigTable.entry input rectangle134 = true := block64.1.1.1.1.1.2
theorem checked153 : quarticRectangleCheck TrigTable.entry input rectangle153 = true := block64.1.1.1.1.2.1
theorem checked164 : quarticRectangleCheck TrigTable.entry input rectangle164 = true := block64.1.1.1.1.2.2
theorem checked165 : quarticRectangleCheck TrigTable.entry input rectangle165 = true := block64.1.1.1.2.1.1
theorem checked089 : quarticRectangleCheck TrigTable.entry input rectangle089 = true := block64.1.1.1.2.1.2
theorem checked090 : quarticRectangleCheck TrigTable.entry input rectangle090 = true := block64.1.1.1.2.2.1
theorem checked122 : quarticRectangleCheck TrigTable.entry input rectangle122 = true := block64.1.1.1.2.2.2
theorem checked081 : quarticRectangleCheck TrigTable.entry input rectangle081 = true := block64.1.1.2.1.1.1
theorem checked141 : quarticRectangleCheck TrigTable.entry input rectangle141 = true := block64.1.1.2.1.1.2
theorem checked142 : quarticRectangleCheck TrigTable.entry input rectangle142 = true := block64.1.1.2.1.2.1
theorem checked144 : quarticRectangleCheck TrigTable.entry input rectangle144 = true := block64.1.1.2.1.2.2
theorem checked154 : quarticRectangleCheck TrigTable.entry input rectangle154 = true := block64.1.1.2.2.1.1
theorem checked091 : quarticRectangleCheck TrigTable.entry input rectangle091 = true := block64.1.1.2.2.1.2
theorem checked019 : quarticRectangleCheck TrigTable.entry input rectangle019 = true := block64.1.1.2.2.2.1
theorem checked020 : quarticRectangleCheck TrigTable.entry input rectangle020 = true := block64.1.1.2.2.2.2
theorem checked027 : quarticRectangleCheck TrigTable.entry input rectangle027 = true := block64.1.2.1.1.1.1
theorem checked032 : quarticRectangleCheck TrigTable.entry input rectangle032 = true := block64.1.2.1.1.1.2
theorem checked034 : quarticRectangleCheck TrigTable.entry input rectangle034 = true := block64.1.2.1.1.2.1
theorem checked000 : quarticRectangleCheck TrigTable.entry input rectangle000 = true := block64.1.2.1.1.2.2
theorem checked123 : quarticRectangleCheck TrigTable.entry input rectangle123 = true := block64.1.2.1.2.1.1
theorem checked135 : quarticRectangleCheck TrigTable.entry input rectangle135 = true := block64.1.2.1.2.1.2
theorem checked136 : quarticRectangleCheck TrigTable.entry input rectangle136 = true := block64.1.2.1.2.2.1
theorem checked143 : quarticRectangleCheck TrigTable.entry input rectangle143 = true := block64.1.2.1.2.2.2
theorem checked155 : quarticRectangleCheck TrigTable.entry input rectangle155 = true := block64.1.2.2.1.1.1
theorem checked092 : quarticRectangleCheck TrigTable.entry input rectangle092 = true := block64.1.2.2.1.1.2
theorem checked167 : quarticRectangleCheck TrigTable.entry input rectangle167 = true := block64.1.2.2.1.2.1
theorem checked137 : quarticRectangleCheck TrigTable.entry input rectangle137 = true := block64.1.2.2.1.2.2
theorem checked138 : quarticRectangleCheck TrigTable.entry input rectangle138 = true := block64.1.2.2.2.1.1
theorem checked156 : quarticRectangleCheck TrigTable.entry input rectangle156 = true := block64.1.2.2.2.1.2
theorem checked157 : quarticRectangleCheck TrigTable.entry input rectangle157 = true := block64.1.2.2.2.2.1
theorem checked093 : quarticRectangleCheck TrigTable.entry input rectangle093 = true := block64.1.2.2.2.2.2
theorem checked168 : quarticRectangleCheck TrigTable.entry input rectangle168 = true := block64.2.1.1.1.1.1
theorem checked004 : quarticRectangleCheck TrigTable.entry input rectangle004 = true := block64.2.1.1.1.1.2
theorem checked021 : quarticRectangleCheck TrigTable.entry input rectangle021 = true := block64.2.1.1.1.2.1
theorem checked022 : quarticRectangleCheck TrigTable.entry input rectangle022 = true := block64.2.1.1.1.2.2
theorem checked028 : quarticRectangleCheck TrigTable.entry input rectangle028 = true := block64.2.1.1.2.1.1
theorem checked033 : quarticRectangleCheck TrigTable.entry input rectangle033 = true := block64.2.1.1.2.1.2
theorem checked035 : quarticRectangleCheck TrigTable.entry input rectangle035 = true := block64.2.1.1.2.2.1
theorem checked139 : quarticRectangleCheck TrigTable.entry input rectangle139 = true := block64.2.1.1.2.2.2
theorem checked140 : quarticRectangleCheck TrigTable.entry input rectangle140 = true := block64.2.1.2.1.1.1
theorem checked158 : quarticRectangleCheck TrigTable.entry input rectangle158 = true := block64.2.1.2.1.1.2
theorem checked159 : quarticRectangleCheck TrigTable.entry input rectangle159 = true := block64.2.1.2.1.2.1
theorem checked094 : quarticRectangleCheck TrigTable.entry input rectangle094 = true := block64.2.1.2.1.2.2
theorem checked169 : quarticRectangleCheck TrigTable.entry input rectangle169 = true := block64.2.1.2.2.1.1
theorem checked173 : quarticRectangleCheck TrigTable.entry input rectangle173 = true := block64.2.1.2.2.1.2
theorem checked174 : quarticRectangleCheck TrigTable.entry input rectangle174 = true := block64.2.1.2.2.2.1
theorem checked193 : quarticRectangleCheck TrigTable.entry input rectangle193 = true := block64.2.1.2.2.2.2
theorem checked194 : quarticRectangleCheck TrigTable.entry input rectangle194 = true := block64.2.2.1.1.1.1
theorem checked111 : quarticRectangleCheck TrigTable.entry input rectangle111 = true := block64.2.2.1.1.1.2
theorem checked203 : quarticRectangleCheck TrigTable.entry input rectangle203 = true := block64.2.2.1.1.2.1
theorem checked036 : quarticRectangleCheck TrigTable.entry input rectangle036 = true := block64.2.2.1.1.2.2
theorem checked037 : quarticRectangleCheck TrigTable.entry input rectangle037 = true := block64.2.2.1.2.1.1
theorem checked038 : quarticRectangleCheck TrigTable.entry input rectangle038 = true := block64.2.2.1.2.1.2
theorem checked048 : quarticRectangleCheck TrigTable.entry input rectangle048 = true := block64.2.2.1.2.2.1
theorem checked061 : quarticRectangleCheck TrigTable.entry input rectangle061 = true := block64.2.2.1.2.2.2
theorem checked063 : quarticRectangleCheck TrigTable.entry input rectangle063 = true := block64.2.2.2.1.1.1
theorem checked001 : quarticRectangleCheck TrigTable.entry input rectangle001 = true := block64.2.2.2.1.1.2
theorem checked175 : quarticRectangleCheck TrigTable.entry input rectangle175 = true := block64.2.2.2.1.2.1
theorem checked176 : quarticRectangleCheck TrigTable.entry input rectangle176 = true := block64.2.2.2.1.2.2
theorem checked195 : quarticRectangleCheck TrigTable.entry input rectangle195 = true := block64.2.2.2.2.1.1
theorem checked196 : quarticRectangleCheck TrigTable.entry input rectangle196 = true := block64.2.2.2.2.1.2
theorem checked112 : quarticRectangleCheck TrigTable.entry input rectangle112 = true := block64.2.2.2.2.2.1
theorem checked204 : quarticRectangleCheck TrigTable.entry input rectangle204 = true := block64.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block128 : ((((((lit 136 140 60 64 = true ∧ lit 136 140 104 108 = true) ∧ (lit 136 140 108 112 = true ∧ lit 136 140 112 116 = true)) ∧ ((lit 136 140 156 160 = true ∧ lit 136 140 160 168 = true) ∧ (lit 136 140 184 188 = true ∧ lit 136 144 80 88 = true))) ∧ (((lit 136 144 88 96 = true ∧ lit 136 144 96 104 = true) ∧ (lit 136 144 168 176 = true ∧ lit 136 144 176 184 = true)) ∧ ((lit 140 144 60 64 = true ∧ lit 140 144 104 112 = true) ∧ (lit 140 144 112 116 = true ∧ lit 140 144 116 120 = true)))) ∧ ((((lit 140 144 120 124 = true ∧ lit 140 144 156 160 = true) ∧ (lit 140 144 160 168 = true ∧ lit 144 148 104 112 = true)) ∧ ((lit 144 148 112 120 = true ∧ lit 144 148 120 124 = true) ∧ (lit 144 148 124 128 = true ∧ lit 144 148 128 132 = true))) ∧ (((lit 144 148 160 164 = true ∧ lit 144 148 164 168 = true) ∧ (lit 144 148 168 176 = true ∧ lit 144 148 176 184 = true)) ∧ ((lit 144 152 64 72 = true ∧ lit 144 152 72 80 = true) ∧ (lit 144 152 80 88 = true ∧ lit 144 152 88 96 = true))))) ∧ (((((lit 144 152 96 104 = true ∧ lit 148 152 104 112 = true) ∧ (lit 148 152 112 120 = true ∧ lit 148 152 120 128 = true)) ∧ ((lit 148 152 128 132 = true ∧ lit 148 152 132 136 = true) ∧ (lit 148 152 164 168 = true ∧ lit 148 152 168 176 = true))) ∧ (((lit 148 152 176 180 = true ∧ lit 152 156 68 72 = true) ∧ (lit 152 156 120 128 = true ∧ lit 152 156 128 136 = true)) ∧ ((lit 152 156 164 168 = true ∧ lit 152 156 168 172 = true) ∧ (lit 152 156 172 176 = true ∧ lit 152 160 72 80 = true)))) ∧ ((((lit 152 160 80 88 = true ∧ lit 152 160 88 96 = true) ∧ (lit 152 160 96 104 = true ∧ lit 152 160 104 112 = true)) ∧ ((lit 152 160 112 120 = true ∧ lit 156 160 120 128 = true) ∧ (lit 156 160 128 136 = true ∧ lit 156 160 136 140 = true))) ∧ (((lit 160 164 76 80 = true ∧ lit 160 164 80 88 = true) ∧ (lit 160 164 136 140 = true ∧ lit 160 164 140 144 = true)) ∧ ((lit 160 168 88 96 = true ∧ lit 160 168 96 104 = true) ∧ (lit 160 168 104 112 = true ∧ lit 160 168 112 120 = true)))))) := by
  decide +kernel
theorem checked170 : quarticRectangleCheck TrigTable.entry input rectangle170 = true := block128.1.1.1.1.1.1
theorem checked177 : quarticRectangleCheck TrigTable.entry input rectangle177 = true := block128.1.1.1.1.1.2
theorem checked178 : quarticRectangleCheck TrigTable.entry input rectangle178 = true := block128.1.1.1.1.2.1
theorem checked179 : quarticRectangleCheck TrigTable.entry input rectangle179 = true := block128.1.1.1.1.2.2
theorem checked197 : quarticRectangleCheck TrigTable.entry input rectangle197 = true := block128.1.1.1.2.1.1
theorem checked113 : quarticRectangleCheck TrigTable.entry input rectangle113 = true := block128.1.1.1.2.1.2
theorem checked205 : quarticRectangleCheck TrigTable.entry input rectangle205 = true := block128.1.1.1.2.2.1
theorem checked039 : quarticRectangleCheck TrigTable.entry input rectangle039 = true := block128.1.1.1.2.2.2
theorem checked040 : quarticRectangleCheck TrigTable.entry input rectangle040 = true := block128.1.1.2.1.1.1
theorem checked049 : quarticRectangleCheck TrigTable.entry input rectangle049 = true := block128.1.1.2.1.1.2
theorem checked062 : quarticRectangleCheck TrigTable.entry input rectangle062 = true := block128.1.1.2.1.2.1
theorem checked064 : quarticRectangleCheck TrigTable.entry input rectangle064 = true := block128.1.1.2.1.2.2
theorem checked171 : quarticRectangleCheck TrigTable.entry input rectangle171 = true := block128.1.1.2.2.1.1
theorem checked095 : quarticRectangleCheck TrigTable.entry input rectangle095 = true := block128.1.1.2.2.1.2
theorem checked180 : quarticRectangleCheck TrigTable.entry input rectangle180 = true := block128.1.1.2.2.2.1
theorem checked181 : quarticRectangleCheck TrigTable.entry input rectangle181 = true := block128.1.1.2.2.2.2
theorem checked182 : quarticRectangleCheck TrigTable.entry input rectangle182 = true := block128.1.2.1.1.1.1
theorem checked198 : quarticRectangleCheck TrigTable.entry input rectangle198 = true := block128.1.2.1.1.1.2
theorem checked114 : quarticRectangleCheck TrigTable.entry input rectangle114 = true := block128.1.2.1.1.2.1
theorem checked096 : quarticRectangleCheck TrigTable.entry input rectangle096 = true := block128.1.2.1.1.2.2
theorem checked098 : quarticRectangleCheck TrigTable.entry input rectangle098 = true := block128.1.2.1.2.1.1
theorem checked183 : quarticRectangleCheck TrigTable.entry input rectangle183 = true := block128.1.2.1.2.1.2
theorem checked184 : quarticRectangleCheck TrigTable.entry input rectangle184 = true := block128.1.2.1.2.2.1
theorem checked199 : quarticRectangleCheck TrigTable.entry input rectangle199 = true := block128.1.2.1.2.2.2
theorem checked206 : quarticRectangleCheck TrigTable.entry input rectangle206 = true := block128.1.2.2.1.1.1
theorem checked207 : quarticRectangleCheck TrigTable.entry input rectangle207 = true := block128.1.2.2.1.1.2
theorem checked115 : quarticRectangleCheck TrigTable.entry input rectangle115 = true := block128.1.2.2.1.2.1
theorem checked117 : quarticRectangleCheck TrigTable.entry input rectangle117 = true := block128.1.2.2.1.2.2
theorem checked041 : quarticRectangleCheck TrigTable.entry input rectangle041 = true := block128.1.2.2.2.1.1
theorem checked042 : quarticRectangleCheck TrigTable.entry input rectangle042 = true := block128.1.2.2.2.1.2
theorem checked044 : quarticRectangleCheck TrigTable.entry input rectangle044 = true := block128.1.2.2.2.2.1
theorem checked045 : quarticRectangleCheck TrigTable.entry input rectangle045 = true := block128.1.2.2.2.2.2
theorem checked050 : quarticRectangleCheck TrigTable.entry input rectangle050 = true := block128.2.1.1.1.1.1
theorem checked097 : quarticRectangleCheck TrigTable.entry input rectangle097 = true := block128.2.1.1.1.1.2
theorem checked099 : quarticRectangleCheck TrigTable.entry input rectangle099 = true := block128.2.1.1.1.2.1
theorem checked100 : quarticRectangleCheck TrigTable.entry input rectangle100 = true := block128.2.1.1.1.2.2
theorem checked200 : quarticRectangleCheck TrigTable.entry input rectangle200 = true := block128.2.1.1.2.1.1
theorem checked201 : quarticRectangleCheck TrigTable.entry input rectangle201 = true := block128.2.1.1.2.1.2
theorem checked208 : quarticRectangleCheck TrigTable.entry input rectangle208 = true := block128.2.1.1.2.2.1
theorem checked116 : quarticRectangleCheck TrigTable.entry input rectangle116 = true := block128.2.1.1.2.2.2
theorem checked212 : quarticRectangleCheck TrigTable.entry input rectangle212 = true := block128.2.1.2.1.1.1
theorem checked172 : quarticRectangleCheck TrigTable.entry input rectangle172 = true := block128.2.1.2.1.1.2
theorem checked101 : quarticRectangleCheck TrigTable.entry input rectangle101 = true := block128.2.1.2.1.2.1
theorem checked109 : quarticRectangleCheck TrigTable.entry input rectangle109 = true := block128.2.1.2.1.2.2
theorem checked209 : quarticRectangleCheck TrigTable.entry input rectangle209 = true := block128.2.1.2.2.1.1
theorem checked210 : quarticRectangleCheck TrigTable.entry input rectangle210 = true := block128.2.1.2.2.1.2
theorem checked211 : quarticRectangleCheck TrigTable.entry input rectangle211 = true := block128.2.1.2.2.2.1
theorem checked043 : quarticRectangleCheck TrigTable.entry input rectangle043 = true := block128.2.1.2.2.2.2
theorem checked046 : quarticRectangleCheck TrigTable.entry input rectangle046 = true := block128.2.2.1.1.1.1
theorem checked047 : quarticRectangleCheck TrigTable.entry input rectangle047 = true := block128.2.2.1.1.1.2
theorem checked051 : quarticRectangleCheck TrigTable.entry input rectangle051 = true := block128.2.2.1.1.2.1
theorem checked052 : quarticRectangleCheck TrigTable.entry input rectangle052 = true := block128.2.2.1.1.2.2
theorem checked053 : quarticRectangleCheck TrigTable.entry input rectangle053 = true := block128.2.2.1.2.1.1
theorem checked102 : quarticRectangleCheck TrigTable.entry input rectangle102 = true := block128.2.2.1.2.1.2
theorem checked110 : quarticRectangleCheck TrigTable.entry input rectangle110 = true := block128.2.2.1.2.2.1
theorem checked202 : quarticRectangleCheck TrigTable.entry input rectangle202 = true := block128.2.2.1.2.2.2
theorem checked185 : quarticRectangleCheck TrigTable.entry input rectangle185 = true := block128.2.2.2.1.1.1
theorem checked103 : quarticRectangleCheck TrigTable.entry input rectangle103 = true := block128.2.2.2.1.1.2
theorem checked213 : quarticRectangleCheck TrigTable.entry input rectangle213 = true := block128.2.2.2.1.2.1
theorem checked214 : quarticRectangleCheck TrigTable.entry input rectangle214 = true := block128.2.2.2.1.2.2
theorem checked054 : quarticRectangleCheck TrigTable.entry input rectangle054 = true := block128.2.2.2.2.1.1
theorem checked055 : quarticRectangleCheck TrigTable.entry input rectangle055 = true := block128.2.2.2.2.1.2
theorem checked056 : quarticRectangleCheck TrigTable.entry input rectangle056 = true := block128.2.2.2.2.2.1
theorem checked058 : quarticRectangleCheck TrigTable.entry input rectangle058 = true := block128.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block192 : ((((lit 160 168 120 128 = true ∧ lit 160 168 128 136 = true) ∧ (lit 164 168 84 88 = true ∧ (lit 164 168 136 144 = true ∧ lit 168 172 88 92 = true))) ∧ ((lit 168 172 92 96 = true ∧ (lit 168 172 96 104 = true ∧ lit 168 172 136 144 = true)) ∧ (lit 168 176 104 112 = true ∧ (lit 168 176 112 128 = true ∧ lit 168 176 128 136 = true)))) ∧ (((lit 172 176 96 100 = true ∧ (lit 172 176 100 104 = true ∧ lit 172 176 136 144 = true)) ∧ (lit 176 180 104 112 = true ∧ (lit 176 180 112 120 = true ∧ lit 176 184 120 128 = true))) ∧ ((lit 176 184 128 136 = true ∧ (lit 180 184 108 112 = true ∧ lit 180 184 112 120 = true)) ∧ (lit 184 188 116 120 = true ∧ (lit 184 188 120 128 = true ∧ lit 184 188 128 136 = true))))) := by
  decide +kernel
theorem checked059 : quarticRectangleCheck TrigTable.entry input rectangle059 = true := block192.1.1.1.1
theorem checked065 : quarticRectangleCheck TrigTable.entry input rectangle065 = true := block192.1.1.1.2
theorem checked186 : quarticRectangleCheck TrigTable.entry input rectangle186 = true := block192.1.1.2.1
theorem checked118 : quarticRectangleCheck TrigTable.entry input rectangle118 = true := block192.1.1.2.2.1
theorem checked187 : quarticRectangleCheck TrigTable.entry input rectangle187 = true := block192.1.1.2.2.2
theorem checked188 : quarticRectangleCheck TrigTable.entry input rectangle188 = true := block192.1.2.1.1
theorem checked104 : quarticRectangleCheck TrigTable.entry input rectangle104 = true := block192.1.2.1.2.1
theorem checked119 : quarticRectangleCheck TrigTable.entry input rectangle119 = true := block192.1.2.1.2.2
theorem checked057 : quarticRectangleCheck TrigTable.entry input rectangle057 = true := block192.1.2.2.1
theorem checked003 : quarticRectangleCheck TrigTable.entry input rectangle003 = true := block192.1.2.2.2.1
theorem checked066 : quarticRectangleCheck TrigTable.entry input rectangle066 = true := block192.1.2.2.2.2
theorem checked189 : quarticRectangleCheck TrigTable.entry input rectangle189 = true := block192.2.1.1.1
theorem checked190 : quarticRectangleCheck TrigTable.entry input rectangle190 = true := block192.2.1.1.2.1
theorem checked120 : quarticRectangleCheck TrigTable.entry input rectangle120 = true := block192.2.1.1.2.2
theorem checked105 : quarticRectangleCheck TrigTable.entry input rectangle105 = true := block192.2.1.2.1
theorem checked106 : quarticRectangleCheck TrigTable.entry input rectangle106 = true := block192.2.1.2.2.1
theorem checked060 : quarticRectangleCheck TrigTable.entry input rectangle060 = true := block192.2.1.2.2.2
theorem checked067 : quarticRectangleCheck TrigTable.entry input rectangle067 = true := block192.2.2.1.1
theorem checked191 : quarticRectangleCheck TrigTable.entry input rectangle191 = true := block192.2.2.1.2.1
theorem checked107 : quarticRectangleCheck TrigTable.entry input rectangle107 = true := block192.2.2.1.2.2
theorem checked192 : quarticRectangleCheck TrigTable.entry input rectangle192 = true := block192.2.2.2.1
theorem checked108 : quarticRectangleCheck TrigTable.entry input rectangle108 = true := block192.2.2.2.2.1
theorem checked121 : quarticRectangleCheck TrigTable.entry input rectangle121 = true := block192.2.2.2.2.2
end EHP.QuarticCertificates.S1P024To032
end
