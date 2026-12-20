import Conjectures.Erdos.P114.M1436
import Conjectures.Erdos.P114.M1414
import Conjectures.Erdos.P114.M1394
section
open Inclusion
namespace EHP.QuarticCertificates.S0P120To128
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def parameterBox : ComplexDyadicInterval := quarticChartBox 0 (quarticParameterRange 120 128) 60
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec 16094180 24) (Dyadic.ofIntWithPrec 17489240 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec (-72153985) 24) (Dyadic.ofIntWithPrec (-62385910) 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec (-2948595) 24) (Dyadic.ofIntWithPrec 2865763 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-69216453) 24) (Dyadic.ofIntWithPrec (-65033555) 24)), (.singleton 0)⟩
  F := (69216453 / 16777216)
  G := (353569 / 2097152)
  gamma := (9924769 / 16777216)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel
end EHP.QuarticCertificates.S0P120To128
end
section
open Inclusion
namespace EHP.QuarticCertificates.S0P120To128
def rectangle000 : GridRectangle := ⟨120, 128, 48, 64⟩
def rectangle001 : GridRectangle := ⟨80, 88, 112, 128⟩
def rectangle002 : GridRectangle := ⟨104, 112, 64, 80⟩
def rectangle003 : GridRectangle := ⟨112, 120, 64, 80⟩
def rectangle004 : GridRectangle := ⟨120, 128, 64, 80⟩
def rectangle005 : GridRectangle := ⟨80, 88, 128, 144⟩
def rectangle006 : GridRectangle := ⟨104, 112, 176, 192⟩
def rectangle007 : GridRectangle := ⟨112, 120, 176, 192⟩
def rectangle008 : GridRectangle := ⟨120, 128, 176, 192⟩
def rectangle009 : GridRectangle := ⟨120, 128, 192, 208⟩
def rectangle010 : GridRectangle := ⟨128, 136, 48, 64⟩
def rectangle011 : GridRectangle := ⟨128, 136, 64, 80⟩
def rectangle012 : GridRectangle := ⟨136, 144, 64, 80⟩
def rectangle013 : GridRectangle := ⟨144, 152, 64, 80⟩
def rectangle014 : GridRectangle := ⟨168, 176, 112, 128⟩
def rectangle015 : GridRectangle := ⟨128, 136, 176, 192⟩
def rectangle016 : GridRectangle := ⟨136, 144, 176, 192⟩
def rectangle017 : GridRectangle := ⟨144, 152, 176, 192⟩
def rectangle018 : GridRectangle := ⟨168, 176, 128, 144⟩
def rectangle019 : GridRectangle := ⟨128, 136, 192, 208⟩
def rectangle020 : GridRectangle := ⟨112, 120, 56, 64⟩
def rectangle021 : GridRectangle := ⟨72, 80, 120, 128⟩
def rectangle022 : GridRectangle := ⟨88, 96, 112, 120⟩
def rectangle023 : GridRectangle := ⟨88, 96, 120, 128⟩
def rectangle024 : GridRectangle := ⟨96, 104, 72, 80⟩
def rectangle025 : GridRectangle := ⟨96, 104, 80, 88⟩
def rectangle026 : GridRectangle := ⟨104, 112, 80, 88⟩
def rectangle027 : GridRectangle := ⟨112, 120, 80, 88⟩
def rectangle028 : GridRectangle := ⟨112, 120, 88, 96⟩
def rectangle029 : GridRectangle := ⟨120, 128, 80, 88⟩
def rectangle030 : GridRectangle := ⟨120, 128, 88, 96⟩
def rectangle031 : GridRectangle := ⟨72, 80, 128, 136⟩
def rectangle032 : GridRectangle := ⟨88, 96, 128, 136⟩
def rectangle033 : GridRectangle := ⟨88, 96, 136, 144⟩
def rectangle034 : GridRectangle := ⟨96, 104, 168, 176⟩
def rectangle035 : GridRectangle := ⟨104, 112, 168, 176⟩
def rectangle036 : GridRectangle := ⟨96, 104, 176, 184⟩
def rectangle037 : GridRectangle := ⟨112, 120, 160, 168⟩
def rectangle038 : GridRectangle := ⟨112, 120, 168, 176⟩
def rectangle039 : GridRectangle := ⟨120, 128, 160, 168⟩
def rectangle040 : GridRectangle := ⟨120, 128, 168, 176⟩
def rectangle041 : GridRectangle := ⟨112, 120, 192, 200⟩
def rectangle042 : GridRectangle := ⟨136, 144, 56, 64⟩
def rectangle043 : GridRectangle := ⟨128, 136, 80, 88⟩
def rectangle044 : GridRectangle := ⟨128, 136, 88, 96⟩
def rectangle045 : GridRectangle := ⟨136, 144, 80, 88⟩
def rectangle046 : GridRectangle := ⟨136, 144, 88, 96⟩
def rectangle047 : GridRectangle := ⟨152, 160, 72, 80⟩
def rectangle048 : GridRectangle := ⟨144, 152, 80, 88⟩
def rectangle049 : GridRectangle := ⟨152, 160, 80, 88⟩
def rectangle050 : GridRectangle := ⟨160, 168, 112, 120⟩
def rectangle051 : GridRectangle := ⟨160, 168, 120, 128⟩
def rectangle052 : GridRectangle := ⟨176, 184, 120, 128⟩
def rectangle053 : GridRectangle := ⟨128, 136, 160, 168⟩
def rectangle054 : GridRectangle := ⟨128, 136, 168, 176⟩
def rectangle055 : GridRectangle := ⟨136, 144, 160, 168⟩
def rectangle056 : GridRectangle := ⟨136, 144, 168, 176⟩
def rectangle057 : GridRectangle := ⟨144, 152, 168, 176⟩
def rectangle058 : GridRectangle := ⟨152, 160, 168, 176⟩
def rectangle059 : GridRectangle := ⟨152, 160, 176, 184⟩
def rectangle060 : GridRectangle := ⟨160, 168, 128, 136⟩
def rectangle061 : GridRectangle := ⟨160, 168, 136, 144⟩
def rectangle062 : GridRectangle := ⟨176, 184, 128, 136⟩
def rectangle063 : GridRectangle := ⟨136, 144, 192, 200⟩
def rectangle064 : GridRectangle := ⟨104, 108, 56, 64⟩
def rectangle065 : GridRectangle := ⟨108, 112, 56, 64⟩
def rectangle066 : GridRectangle := ⟨116, 120, 48, 56⟩
def rectangle067 : GridRectangle := ⟨92, 96, 80, 88⟩
def rectangle068 : GridRectangle := ⟨92, 96, 88, 96⟩
def rectangle069 : GridRectangle := ⟨68, 72, 120, 128⟩
def rectangle070 : GridRectangle := ⟨72, 76, 112, 120⟩
def rectangle071 : GridRectangle := ⟨76, 80, 112, 120⟩
def rectangle072 : GridRectangle := ⟨80, 84, 104, 112⟩
def rectangle073 : GridRectangle := ⟨84, 88, 104, 112⟩
def rectangle074 : GridRectangle := ⟨88, 92, 96, 104⟩
def rectangle075 : GridRectangle := ⟨92, 96, 96, 104⟩
def rectangle076 : GridRectangle := ⟨88, 92, 104, 112⟩
def rectangle077 : GridRectangle := ⟨92, 96, 104, 112⟩
def rectangle078 : GridRectangle := ⟨100, 104, 64, 72⟩
def rectangle079 : GridRectangle := ⟨96, 100, 88, 96⟩
def rectangle080 : GridRectangle := ⟨100, 104, 88, 96⟩
def rectangle081 : GridRectangle := ⟨104, 108, 88, 96⟩
def rectangle082 : GridRectangle := ⟨108, 112, 88, 96⟩
def rectangle083 : GridRectangle := ⟨96, 100, 96, 104⟩
def rectangle084 : GridRectangle := ⟨96, 100, 104, 112⟩
def rectangle085 : GridRectangle := ⟨96, 100, 112, 120⟩
def rectangle086 : GridRectangle := ⟨100, 104, 112, 120⟩
def rectangle087 : GridRectangle := ⟨96, 100, 120, 128⟩
def rectangle088 : GridRectangle := ⟨100, 104, 120, 128⟩
def rectangle089 : GridRectangle := ⟨120, 124, 96, 104⟩
def rectangle090 : GridRectangle := ⟨124, 128, 96, 104⟩
def rectangle091 : GridRectangle := ⟨68, 72, 128, 136⟩
def rectangle092 : GridRectangle := ⟨72, 76, 136, 144⟩
def rectangle093 : GridRectangle := ⟨76, 80, 136, 144⟩
def rectangle094 : GridRectangle := ⟨80, 84, 144, 152⟩
def rectangle095 : GridRectangle := ⟨84, 88, 144, 152⟩
def rectangle096 : GridRectangle := ⟨88, 92, 144, 152⟩
def rectangle097 : GridRectangle := ⟨92, 96, 144, 152⟩
def rectangle098 : GridRectangle := ⟨88, 92, 152, 160⟩
def rectangle099 : GridRectangle := ⟨92, 96, 152, 160⟩
def rectangle100 : GridRectangle := ⟨92, 96, 160, 168⟩
def rectangle101 : GridRectangle := ⟨92, 96, 168, 176⟩
def rectangle102 : GridRectangle := ⟨96, 100, 128, 136⟩
def rectangle103 : GridRectangle := ⟨100, 104, 128, 136⟩
def rectangle104 : GridRectangle := ⟨96, 100, 136, 144⟩
def rectangle105 : GridRectangle := ⟨100, 104, 136, 144⟩
def rectangle106 : GridRectangle := ⟨96, 100, 144, 152⟩
def rectangle107 : GridRectangle := ⟨96, 100, 152, 160⟩
def rectangle108 : GridRectangle := ⟨120, 124, 152, 160⟩
def rectangle109 : GridRectangle := ⟨124, 128, 152, 160⟩
def rectangle110 : GridRectangle := ⟨96, 100, 160, 168⟩
def rectangle111 : GridRectangle := ⟨100, 104, 160, 168⟩
def rectangle112 : GridRectangle := ⟨104, 108, 160, 168⟩
def rectangle113 : GridRectangle := ⟨108, 112, 160, 168⟩
def rectangle114 : GridRectangle := ⟨100, 104, 184, 192⟩
def rectangle115 : GridRectangle := ⟨104, 108, 192, 200⟩
def rectangle116 : GridRectangle := ⟨108, 112, 192, 200⟩
def rectangle117 : GridRectangle := ⟨116, 120, 200, 208⟩
def rectangle118 : GridRectangle := ⟨136, 140, 48, 56⟩
def rectangle119 : GridRectangle := ⟨144, 148, 56, 64⟩
def rectangle120 : GridRectangle := ⟨148, 152, 56, 64⟩
def rectangle121 : GridRectangle := ⟨152, 156, 64, 72⟩
def rectangle122 : GridRectangle := ⟨144, 148, 88, 96⟩
def rectangle123 : GridRectangle := ⟨148, 152, 88, 96⟩
def rectangle124 : GridRectangle := ⟨152, 156, 88, 96⟩
def rectangle125 : GridRectangle := ⟨156, 160, 88, 96⟩
def rectangle126 : GridRectangle := ⟨128, 132, 96, 104⟩
def rectangle127 : GridRectangle := ⟨132, 136, 96, 104⟩
def rectangle128 : GridRectangle := ⟨156, 160, 96, 104⟩
def rectangle129 : GridRectangle := ⟨156, 160, 104, 112⟩
def rectangle130 : GridRectangle := ⟨152, 156, 112, 120⟩
def rectangle131 : GridRectangle := ⟨156, 160, 112, 120⟩
def rectangle132 : GridRectangle := ⟨152, 156, 120, 128⟩
def rectangle133 : GridRectangle := ⟨156, 160, 120, 128⟩
def rectangle134 : GridRectangle := ⟨160, 164, 80, 88⟩
def rectangle135 : GridRectangle := ⟨160, 164, 88, 96⟩
def rectangle136 : GridRectangle := ⟨160, 164, 96, 104⟩
def rectangle137 : GridRectangle := ⟨164, 168, 96, 104⟩
def rectangle138 : GridRectangle := ⟨160, 164, 104, 112⟩
def rectangle139 : GridRectangle := ⟨164, 168, 104, 112⟩
def rectangle140 : GridRectangle := ⟨168, 172, 104, 112⟩
def rectangle141 : GridRectangle := ⟨172, 176, 104, 112⟩
def rectangle142 : GridRectangle := ⟨176, 180, 112, 120⟩
def rectangle143 : GridRectangle := ⟨180, 184, 112, 120⟩
def rectangle144 : GridRectangle := ⟨184, 188, 120, 128⟩
def rectangle145 : GridRectangle := ⟨128, 132, 152, 160⟩
def rectangle146 : GridRectangle := ⟨132, 136, 152, 160⟩
def rectangle147 : GridRectangle := ⟨152, 156, 128, 136⟩
def rectangle148 : GridRectangle := ⟨156, 160, 128, 136⟩
def rectangle149 : GridRectangle := ⟨152, 156, 136, 144⟩
def rectangle150 : GridRectangle := ⟨156, 160, 136, 144⟩
def rectangle151 : GridRectangle := ⟨156, 160, 144, 152⟩
def rectangle152 : GridRectangle := ⟨156, 160, 152, 160⟩
def rectangle153 : GridRectangle := ⟨144, 148, 160, 168⟩
def rectangle154 : GridRectangle := ⟨148, 152, 160, 168⟩
def rectangle155 : GridRectangle := ⟨152, 156, 160, 168⟩
def rectangle156 : GridRectangle := ⟨156, 160, 160, 168⟩
def rectangle157 : GridRectangle := ⟨152, 156, 184, 192⟩
def rectangle158 : GridRectangle := ⟨160, 164, 144, 152⟩
def rectangle159 : GridRectangle := ⟨164, 168, 144, 152⟩
def rectangle160 : GridRectangle := ⟨160, 164, 152, 160⟩
def rectangle161 : GridRectangle := ⟨164, 168, 152, 160⟩
def rectangle162 : GridRectangle := ⟨168, 172, 144, 152⟩
def rectangle163 : GridRectangle := ⟨172, 176, 144, 152⟩
def rectangle164 : GridRectangle := ⟨176, 180, 136, 144⟩
def rectangle165 : GridRectangle := ⟨180, 184, 136, 144⟩

def lit (k₀ k₁ j₀ j₁ : ℕ) : Bool :=
  witnessRectangleCheck TrigTable.entry 4 k₀ k₁ j₀ j₁ input.F input.G input.E input.J input.C input.Z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block0 : ((((((lit 68 72 120 128 = true ∧ lit 68 72 128 136 = true) ∧ (lit 72 76 112 120 = true ∧ lit 72 76 136 144 = true)) ∧ ((lit 72 80 120 128 = true ∧ lit 72 80 128 136 = true) ∧ (lit 76 80 112 120 = true ∧ lit 76 80 136 144 = true))) ∧ (((lit 80 84 104 112 = true ∧ lit 80 84 144 152 = true) ∧ (lit 80 88 112 128 = true ∧ lit 80 88 128 144 = true)) ∧ ((lit 84 88 104 112 = true ∧ lit 84 88 144 152 = true) ∧ (lit 88 92 96 104 = true ∧ lit 88 92 104 112 = true)))) ∧ ((((lit 88 92 144 152 = true ∧ lit 88 92 152 160 = true) ∧ (lit 88 96 112 120 = true ∧ lit 88 96 120 128 = true)) ∧ ((lit 88 96 128 136 = true ∧ lit 88 96 136 144 = true) ∧ (lit 92 96 80 88 = true ∧ lit 92 96 88 96 = true))) ∧ (((lit 92 96 96 104 = true ∧ lit 92 96 104 112 = true) ∧ (lit 92 96 144 152 = true ∧ lit 92 96 152 160 = true)) ∧ ((lit 92 96 160 168 = true ∧ lit 92 96 168 176 = true) ∧ (lit 96 100 88 96 = true ∧ lit 96 100 96 104 = true))))) ∧ (((((lit 96 100 104 112 = true ∧ lit 96 100 112 120 = true) ∧ (lit 96 100 120 128 = true ∧ lit 96 100 128 136 = true)) ∧ ((lit 96 100 136 144 = true ∧ lit 96 100 144 152 = true) ∧ (lit 96 100 152 160 = true ∧ lit 96 100 160 168 = true))) ∧ (((lit 96 104 72 80 = true ∧ lit 96 104 80 88 = true) ∧ (lit 96 104 168 176 = true ∧ lit 96 104 176 184 = true)) ∧ ((lit 100 104 64 72 = true ∧ lit 100 104 88 96 = true) ∧ (lit 100 104 112 120 = true ∧ lit 100 104 120 128 = true)))) ∧ ((((lit 100 104 128 136 = true ∧ lit 100 104 136 144 = true) ∧ (lit 100 104 160 168 = true ∧ lit 100 104 184 192 = true)) ∧ ((lit 104 108 56 64 = true ∧ lit 104 108 88 96 = true) ∧ (lit 104 108 160 168 = true ∧ lit 104 108 192 200 = true))) ∧ (((lit 104 112 64 80 = true ∧ lit 104 112 80 88 = true) ∧ (lit 104 112 168 176 = true ∧ lit 104 112 176 192 = true)) ∧ ((lit 108 112 56 64 = true ∧ lit 108 112 88 96 = true) ∧ (lit 108 112 160 168 = true ∧ lit 108 112 192 200 = true)))))) := by
  decide +kernel
theorem checked069 : quarticRectangleCheck TrigTable.entry input rectangle069 = true := block0.1.1.1.1.1.1
theorem checked091 : quarticRectangleCheck TrigTable.entry input rectangle091 = true := block0.1.1.1.1.1.2
theorem checked070 : quarticRectangleCheck TrigTable.entry input rectangle070 = true := block0.1.1.1.1.2.1
theorem checked092 : quarticRectangleCheck TrigTable.entry input rectangle092 = true := block0.1.1.1.1.2.2
theorem checked021 : quarticRectangleCheck TrigTable.entry input rectangle021 = true := block0.1.1.1.2.1.1
theorem checked031 : quarticRectangleCheck TrigTable.entry input rectangle031 = true := block0.1.1.1.2.1.2
theorem checked071 : quarticRectangleCheck TrigTable.entry input rectangle071 = true := block0.1.1.1.2.2.1
theorem checked093 : quarticRectangleCheck TrigTable.entry input rectangle093 = true := block0.1.1.1.2.2.2
theorem checked072 : quarticRectangleCheck TrigTable.entry input rectangle072 = true := block0.1.1.2.1.1.1
theorem checked094 : quarticRectangleCheck TrigTable.entry input rectangle094 = true := block0.1.1.2.1.1.2
theorem checked001 : quarticRectangleCheck TrigTable.entry input rectangle001 = true := block0.1.1.2.1.2.1
theorem checked005 : quarticRectangleCheck TrigTable.entry input rectangle005 = true := block0.1.1.2.1.2.2
theorem checked073 : quarticRectangleCheck TrigTable.entry input rectangle073 = true := block0.1.1.2.2.1.1
theorem checked095 : quarticRectangleCheck TrigTable.entry input rectangle095 = true := block0.1.1.2.2.1.2
theorem checked074 : quarticRectangleCheck TrigTable.entry input rectangle074 = true := block0.1.1.2.2.2.1
theorem checked076 : quarticRectangleCheck TrigTable.entry input rectangle076 = true := block0.1.1.2.2.2.2
theorem checked096 : quarticRectangleCheck TrigTable.entry input rectangle096 = true := block0.1.2.1.1.1.1
theorem checked098 : quarticRectangleCheck TrigTable.entry input rectangle098 = true := block0.1.2.1.1.1.2
theorem checked022 : quarticRectangleCheck TrigTable.entry input rectangle022 = true := block0.1.2.1.1.2.1
theorem checked023 : quarticRectangleCheck TrigTable.entry input rectangle023 = true := block0.1.2.1.1.2.2
theorem checked032 : quarticRectangleCheck TrigTable.entry input rectangle032 = true := block0.1.2.1.2.1.1
theorem checked033 : quarticRectangleCheck TrigTable.entry input rectangle033 = true := block0.1.2.1.2.1.2
theorem checked067 : quarticRectangleCheck TrigTable.entry input rectangle067 = true := block0.1.2.1.2.2.1
theorem checked068 : quarticRectangleCheck TrigTable.entry input rectangle068 = true := block0.1.2.1.2.2.2
theorem checked075 : quarticRectangleCheck TrigTable.entry input rectangle075 = true := block0.1.2.2.1.1.1
theorem checked077 : quarticRectangleCheck TrigTable.entry input rectangle077 = true := block0.1.2.2.1.1.2
theorem checked097 : quarticRectangleCheck TrigTable.entry input rectangle097 = true := block0.1.2.2.1.2.1
theorem checked099 : quarticRectangleCheck TrigTable.entry input rectangle099 = true := block0.1.2.2.1.2.2
theorem checked100 : quarticRectangleCheck TrigTable.entry input rectangle100 = true := block0.1.2.2.2.1.1
theorem checked101 : quarticRectangleCheck TrigTable.entry input rectangle101 = true := block0.1.2.2.2.1.2
theorem checked079 : quarticRectangleCheck TrigTable.entry input rectangle079 = true := block0.1.2.2.2.2.1
theorem checked083 : quarticRectangleCheck TrigTable.entry input rectangle083 = true := block0.1.2.2.2.2.2
theorem checked084 : quarticRectangleCheck TrigTable.entry input rectangle084 = true := block0.2.1.1.1.1.1
theorem checked085 : quarticRectangleCheck TrigTable.entry input rectangle085 = true := block0.2.1.1.1.1.2
theorem checked087 : quarticRectangleCheck TrigTable.entry input rectangle087 = true := block0.2.1.1.1.2.1
theorem checked102 : quarticRectangleCheck TrigTable.entry input rectangle102 = true := block0.2.1.1.1.2.2
theorem checked104 : quarticRectangleCheck TrigTable.entry input rectangle104 = true := block0.2.1.1.2.1.1
theorem checked106 : quarticRectangleCheck TrigTable.entry input rectangle106 = true := block0.2.1.1.2.1.2
theorem checked107 : quarticRectangleCheck TrigTable.entry input rectangle107 = true := block0.2.1.1.2.2.1
theorem checked110 : quarticRectangleCheck TrigTable.entry input rectangle110 = true := block0.2.1.1.2.2.2
theorem checked024 : quarticRectangleCheck TrigTable.entry input rectangle024 = true := block0.2.1.2.1.1.1
theorem checked025 : quarticRectangleCheck TrigTable.entry input rectangle025 = true := block0.2.1.2.1.1.2
theorem checked034 : quarticRectangleCheck TrigTable.entry input rectangle034 = true := block0.2.1.2.1.2.1
theorem checked036 : quarticRectangleCheck TrigTable.entry input rectangle036 = true := block0.2.1.2.1.2.2
theorem checked078 : quarticRectangleCheck TrigTable.entry input rectangle078 = true := block0.2.1.2.2.1.1
theorem checked080 : quarticRectangleCheck TrigTable.entry input rectangle080 = true := block0.2.1.2.2.1.2
theorem checked086 : quarticRectangleCheck TrigTable.entry input rectangle086 = true := block0.2.1.2.2.2.1
theorem checked088 : quarticRectangleCheck TrigTable.entry input rectangle088 = true := block0.2.1.2.2.2.2
theorem checked103 : quarticRectangleCheck TrigTable.entry input rectangle103 = true := block0.2.2.1.1.1.1
theorem checked105 : quarticRectangleCheck TrigTable.entry input rectangle105 = true := block0.2.2.1.1.1.2
theorem checked111 : quarticRectangleCheck TrigTable.entry input rectangle111 = true := block0.2.2.1.1.2.1
theorem checked114 : quarticRectangleCheck TrigTable.entry input rectangle114 = true := block0.2.2.1.1.2.2
theorem checked064 : quarticRectangleCheck TrigTable.entry input rectangle064 = true := block0.2.2.1.2.1.1
theorem checked081 : quarticRectangleCheck TrigTable.entry input rectangle081 = true := block0.2.2.1.2.1.2
theorem checked112 : quarticRectangleCheck TrigTable.entry input rectangle112 = true := block0.2.2.1.2.2.1
theorem checked115 : quarticRectangleCheck TrigTable.entry input rectangle115 = true := block0.2.2.1.2.2.2
theorem checked002 : quarticRectangleCheck TrigTable.entry input rectangle002 = true := block0.2.2.2.1.1.1
theorem checked026 : quarticRectangleCheck TrigTable.entry input rectangle026 = true := block0.2.2.2.1.1.2
theorem checked035 : quarticRectangleCheck TrigTable.entry input rectangle035 = true := block0.2.2.2.1.2.1
theorem checked006 : quarticRectangleCheck TrigTable.entry input rectangle006 = true := block0.2.2.2.1.2.2
theorem checked065 : quarticRectangleCheck TrigTable.entry input rectangle065 = true := block0.2.2.2.2.1.1
theorem checked082 : quarticRectangleCheck TrigTable.entry input rectangle082 = true := block0.2.2.2.2.1.2
theorem checked113 : quarticRectangleCheck TrigTable.entry input rectangle113 = true := block0.2.2.2.2.2.1
theorem checked116 : quarticRectangleCheck TrigTable.entry input rectangle116 = true := block0.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block64 : ((((((lit 112 120 56 64 = true ∧ lit 112 120 64 80 = true) ∧ (lit 112 120 80 88 = true ∧ lit 112 120 88 96 = true)) ∧ ((lit 112 120 160 168 = true ∧ lit 112 120 168 176 = true) ∧ (lit 112 120 176 192 = true ∧ lit 112 120 192 200 = true))) ∧ (((lit 116 120 48 56 = true ∧ lit 116 120 200 208 = true) ∧ (lit 120 124 96 104 = true ∧ lit 120 124 152 160 = true)) ∧ ((lit 120 128 48 64 = true ∧ lit 120 128 64 80 = true) ∧ (lit 120 128 80 88 = true ∧ lit 120 128 88 96 = true)))) ∧ ((((lit 120 128 160 168 = true ∧ lit 120 128 168 176 = true) ∧ (lit 120 128 176 192 = true ∧ lit 120 128 192 208 = true)) ∧ ((lit 124 128 96 104 = true ∧ lit 124 128 152 160 = true) ∧ (lit 128 132 96 104 = true ∧ lit 128 132 152 160 = true))) ∧ (((lit 128 136 48 64 = true ∧ lit 128 136 64 80 = true) ∧ (lit 128 136 80 88 = true ∧ lit 128 136 88 96 = true)) ∧ ((lit 128 136 160 168 = true ∧ lit 128 136 168 176 = true) ∧ (lit 128 136 176 192 = true ∧ lit 128 136 192 208 = true))))) ∧ (((((lit 132 136 96 104 = true ∧ lit 132 136 152 160 = true) ∧ (lit 136 140 48 56 = true ∧ lit 136 144 56 64 = true)) ∧ ((lit 136 144 64 80 = true ∧ lit 136 144 80 88 = true) ∧ (lit 136 144 88 96 = true ∧ lit 136 144 160 168 = true))) ∧ (((lit 136 144 168 176 = true ∧ lit 136 144 176 192 = true) ∧ (lit 136 144 192 200 = true ∧ lit 144 148 56 64 = true)) ∧ ((lit 144 148 88 96 = true ∧ lit 144 148 160 168 = true) ∧ (lit 144 152 64 80 = true ∧ lit 144 152 80 88 = true)))) ∧ ((((lit 144 152 168 176 = true ∧ lit 144 152 176 192 = true) ∧ (lit 148 152 56 64 = true ∧ lit 148 152 88 96 = true)) ∧ ((lit 148 152 160 168 = true ∧ lit 152 156 64 72 = true) ∧ (lit 152 156 88 96 = true ∧ lit 152 156 112 120 = true))) ∧ (((lit 152 156 120 128 = true ∧ lit 152 156 128 136 = true) ∧ (lit 152 156 136 144 = true ∧ lit 152 156 160 168 = true)) ∧ ((lit 152 156 184 192 = true ∧ lit 152 160 72 80 = true) ∧ (lit 152 160 80 88 = true ∧ lit 152 160 168 176 = true)))))) := by
  decide +kernel
theorem checked020 : quarticRectangleCheck TrigTable.entry input rectangle020 = true := block64.1.1.1.1.1.1
theorem checked003 : quarticRectangleCheck TrigTable.entry input rectangle003 = true := block64.1.1.1.1.1.2
theorem checked027 : quarticRectangleCheck TrigTable.entry input rectangle027 = true := block64.1.1.1.1.2.1
theorem checked028 : quarticRectangleCheck TrigTable.entry input rectangle028 = true := block64.1.1.1.1.2.2
theorem checked037 : quarticRectangleCheck TrigTable.entry input rectangle037 = true := block64.1.1.1.2.1.1
theorem checked038 : quarticRectangleCheck TrigTable.entry input rectangle038 = true := block64.1.1.1.2.1.2
theorem checked007 : quarticRectangleCheck TrigTable.entry input rectangle007 = true := block64.1.1.1.2.2.1
theorem checked041 : quarticRectangleCheck TrigTable.entry input rectangle041 = true := block64.1.1.1.2.2.2
theorem checked066 : quarticRectangleCheck TrigTable.entry input rectangle066 = true := block64.1.1.2.1.1.1
theorem checked117 : quarticRectangleCheck TrigTable.entry input rectangle117 = true := block64.1.1.2.1.1.2
theorem checked089 : quarticRectangleCheck TrigTable.entry input rectangle089 = true := block64.1.1.2.1.2.1
theorem checked108 : quarticRectangleCheck TrigTable.entry input rectangle108 = true := block64.1.1.2.1.2.2
theorem checked000 : quarticRectangleCheck TrigTable.entry input rectangle000 = true := block64.1.1.2.2.1.1
theorem checked004 : quarticRectangleCheck TrigTable.entry input rectangle004 = true := block64.1.1.2.2.1.2
theorem checked029 : quarticRectangleCheck TrigTable.entry input rectangle029 = true := block64.1.1.2.2.2.1
theorem checked030 : quarticRectangleCheck TrigTable.entry input rectangle030 = true := block64.1.1.2.2.2.2
theorem checked039 : quarticRectangleCheck TrigTable.entry input rectangle039 = true := block64.1.2.1.1.1.1
theorem checked040 : quarticRectangleCheck TrigTable.entry input rectangle040 = true := block64.1.2.1.1.1.2
theorem checked008 : quarticRectangleCheck TrigTable.entry input rectangle008 = true := block64.1.2.1.1.2.1
theorem checked009 : quarticRectangleCheck TrigTable.entry input rectangle009 = true := block64.1.2.1.1.2.2
theorem checked090 : quarticRectangleCheck TrigTable.entry input rectangle090 = true := block64.1.2.1.2.1.1
theorem checked109 : quarticRectangleCheck TrigTable.entry input rectangle109 = true := block64.1.2.1.2.1.2
theorem checked126 : quarticRectangleCheck TrigTable.entry input rectangle126 = true := block64.1.2.1.2.2.1
theorem checked145 : quarticRectangleCheck TrigTable.entry input rectangle145 = true := block64.1.2.1.2.2.2
theorem checked010 : quarticRectangleCheck TrigTable.entry input rectangle010 = true := block64.1.2.2.1.1.1
theorem checked011 : quarticRectangleCheck TrigTable.entry input rectangle011 = true := block64.1.2.2.1.1.2
theorem checked043 : quarticRectangleCheck TrigTable.entry input rectangle043 = true := block64.1.2.2.1.2.1
theorem checked044 : quarticRectangleCheck TrigTable.entry input rectangle044 = true := block64.1.2.2.1.2.2
theorem checked053 : quarticRectangleCheck TrigTable.entry input rectangle053 = true := block64.1.2.2.2.1.1
theorem checked054 : quarticRectangleCheck TrigTable.entry input rectangle054 = true := block64.1.2.2.2.1.2
theorem checked015 : quarticRectangleCheck TrigTable.entry input rectangle015 = true := block64.1.2.2.2.2.1
theorem checked019 : quarticRectangleCheck TrigTable.entry input rectangle019 = true := block64.1.2.2.2.2.2
theorem checked127 : quarticRectangleCheck TrigTable.entry input rectangle127 = true := block64.2.1.1.1.1.1
theorem checked146 : quarticRectangleCheck TrigTable.entry input rectangle146 = true := block64.2.1.1.1.1.2
theorem checked118 : quarticRectangleCheck TrigTable.entry input rectangle118 = true := block64.2.1.1.1.2.1
theorem checked042 : quarticRectangleCheck TrigTable.entry input rectangle042 = true := block64.2.1.1.1.2.2
theorem checked012 : quarticRectangleCheck TrigTable.entry input rectangle012 = true := block64.2.1.1.2.1.1
theorem checked045 : quarticRectangleCheck TrigTable.entry input rectangle045 = true := block64.2.1.1.2.1.2
theorem checked046 : quarticRectangleCheck TrigTable.entry input rectangle046 = true := block64.2.1.1.2.2.1
theorem checked055 : quarticRectangleCheck TrigTable.entry input rectangle055 = true := block64.2.1.1.2.2.2
theorem checked056 : quarticRectangleCheck TrigTable.entry input rectangle056 = true := block64.2.1.2.1.1.1
theorem checked016 : quarticRectangleCheck TrigTable.entry input rectangle016 = true := block64.2.1.2.1.1.2
theorem checked063 : quarticRectangleCheck TrigTable.entry input rectangle063 = true := block64.2.1.2.1.2.1
theorem checked119 : quarticRectangleCheck TrigTable.entry input rectangle119 = true := block64.2.1.2.1.2.2
theorem checked122 : quarticRectangleCheck TrigTable.entry input rectangle122 = true := block64.2.1.2.2.1.1
theorem checked153 : quarticRectangleCheck TrigTable.entry input rectangle153 = true := block64.2.1.2.2.1.2
theorem checked013 : quarticRectangleCheck TrigTable.entry input rectangle013 = true := block64.2.1.2.2.2.1
theorem checked048 : quarticRectangleCheck TrigTable.entry input rectangle048 = true := block64.2.1.2.2.2.2
theorem checked057 : quarticRectangleCheck TrigTable.entry input rectangle057 = true := block64.2.2.1.1.1.1
theorem checked017 : quarticRectangleCheck TrigTable.entry input rectangle017 = true := block64.2.2.1.1.1.2
theorem checked120 : quarticRectangleCheck TrigTable.entry input rectangle120 = true := block64.2.2.1.1.2.1
theorem checked123 : quarticRectangleCheck TrigTable.entry input rectangle123 = true := block64.2.2.1.1.2.2
theorem checked154 : quarticRectangleCheck TrigTable.entry input rectangle154 = true := block64.2.2.1.2.1.1
theorem checked121 : quarticRectangleCheck TrigTable.entry input rectangle121 = true := block64.2.2.1.2.1.2
theorem checked124 : quarticRectangleCheck TrigTable.entry input rectangle124 = true := block64.2.2.1.2.2.1
theorem checked130 : quarticRectangleCheck TrigTable.entry input rectangle130 = true := block64.2.2.1.2.2.2
theorem checked132 : quarticRectangleCheck TrigTable.entry input rectangle132 = true := block64.2.2.2.1.1.1
theorem checked147 : quarticRectangleCheck TrigTable.entry input rectangle147 = true := block64.2.2.2.1.1.2
theorem checked149 : quarticRectangleCheck TrigTable.entry input rectangle149 = true := block64.2.2.2.1.2.1
theorem checked155 : quarticRectangleCheck TrigTable.entry input rectangle155 = true := block64.2.2.2.1.2.2
theorem checked157 : quarticRectangleCheck TrigTable.entry input rectangle157 = true := block64.2.2.2.2.1.1
theorem checked047 : quarticRectangleCheck TrigTable.entry input rectangle047 = true := block64.2.2.2.2.1.2
theorem checked049 : quarticRectangleCheck TrigTable.entry input rectangle049 = true := block64.2.2.2.2.2.1
theorem checked058 : quarticRectangleCheck TrigTable.entry input rectangle058 = true := block64.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block128 : (((((lit 152 160 176 184 = true ∧ lit 156 160 88 96 = true) ∧ (lit 156 160 96 104 = true ∧ lit 156 160 104 112 = true)) ∧ ((lit 156 160 112 120 = true ∧ lit 156 160 120 128 = true) ∧ (lit 156 160 128 136 = true ∧ (lit 156 160 136 144 = true ∧ lit 156 160 144 152 = true)))) ∧ (((lit 156 160 152 160 = true ∧ lit 156 160 160 168 = true) ∧ (lit 160 164 80 88 = true ∧ (lit 160 164 88 96 = true ∧ lit 160 164 96 104 = true))) ∧ ((lit 160 164 104 112 = true ∧ lit 160 164 144 152 = true) ∧ (lit 160 164 152 160 = true ∧ (lit 160 168 112 120 = true ∧ lit 160 168 120 128 = true))))) ∧ ((((lit 160 168 128 136 = true ∧ lit 160 168 136 144 = true) ∧ (lit 164 168 96 104 = true ∧ lit 164 168 104 112 = true)) ∧ ((lit 164 168 144 152 = true ∧ lit 164 168 152 160 = true) ∧ (lit 168 172 104 112 = true ∧ (lit 168 172 144 152 = true ∧ lit 168 176 112 128 = true)))) ∧ (((lit 168 176 128 144 = true ∧ lit 172 176 104 112 = true) ∧ (lit 172 176 144 152 = true ∧ (lit 176 180 112 120 = true ∧ lit 176 180 136 144 = true))) ∧ ((lit 176 184 120 128 = true ∧ lit 176 184 128 136 = true) ∧ (lit 180 184 112 120 = true ∧ (lit 180 184 136 144 = true ∧ lit 184 188 120 128 = true)))))) := by
  decide +kernel
theorem checked059 : quarticRectangleCheck TrigTable.entry input rectangle059 = true := block128.1.1.1.1.1
theorem checked125 : quarticRectangleCheck TrigTable.entry input rectangle125 = true := block128.1.1.1.1.2
theorem checked128 : quarticRectangleCheck TrigTable.entry input rectangle128 = true := block128.1.1.1.2.1
theorem checked129 : quarticRectangleCheck TrigTable.entry input rectangle129 = true := block128.1.1.1.2.2
theorem checked131 : quarticRectangleCheck TrigTable.entry input rectangle131 = true := block128.1.1.2.1.1
theorem checked133 : quarticRectangleCheck TrigTable.entry input rectangle133 = true := block128.1.1.2.1.2
theorem checked148 : quarticRectangleCheck TrigTable.entry input rectangle148 = true := block128.1.1.2.2.1
theorem checked150 : quarticRectangleCheck TrigTable.entry input rectangle150 = true := block128.1.1.2.2.2.1
theorem checked151 : quarticRectangleCheck TrigTable.entry input rectangle151 = true := block128.1.1.2.2.2.2
theorem checked152 : quarticRectangleCheck TrigTable.entry input rectangle152 = true := block128.1.2.1.1.1
theorem checked156 : quarticRectangleCheck TrigTable.entry input rectangle156 = true := block128.1.2.1.1.2
theorem checked134 : quarticRectangleCheck TrigTable.entry input rectangle134 = true := block128.1.2.1.2.1
theorem checked135 : quarticRectangleCheck TrigTable.entry input rectangle135 = true := block128.1.2.1.2.2.1
theorem checked136 : quarticRectangleCheck TrigTable.entry input rectangle136 = true := block128.1.2.1.2.2.2
theorem checked138 : quarticRectangleCheck TrigTable.entry input rectangle138 = true := block128.1.2.2.1.1
theorem checked158 : quarticRectangleCheck TrigTable.entry input rectangle158 = true := block128.1.2.2.1.2
theorem checked160 : quarticRectangleCheck TrigTable.entry input rectangle160 = true := block128.1.2.2.2.1
theorem checked050 : quarticRectangleCheck TrigTable.entry input rectangle050 = true := block128.1.2.2.2.2.1
theorem checked051 : quarticRectangleCheck TrigTable.entry input rectangle051 = true := block128.1.2.2.2.2.2
theorem checked060 : quarticRectangleCheck TrigTable.entry input rectangle060 = true := block128.2.1.1.1.1
theorem checked061 : quarticRectangleCheck TrigTable.entry input rectangle061 = true := block128.2.1.1.1.2
theorem checked137 : quarticRectangleCheck TrigTable.entry input rectangle137 = true := block128.2.1.1.2.1
theorem checked139 : quarticRectangleCheck TrigTable.entry input rectangle139 = true := block128.2.1.1.2.2
theorem checked159 : quarticRectangleCheck TrigTable.entry input rectangle159 = true := block128.2.1.2.1.1
theorem checked161 : quarticRectangleCheck TrigTable.entry input rectangle161 = true := block128.2.1.2.1.2
theorem checked140 : quarticRectangleCheck TrigTable.entry input rectangle140 = true := block128.2.1.2.2.1
theorem checked162 : quarticRectangleCheck TrigTable.entry input rectangle162 = true := block128.2.1.2.2.2.1
theorem checked014 : quarticRectangleCheck TrigTable.entry input rectangle014 = true := block128.2.1.2.2.2.2
theorem checked018 : quarticRectangleCheck TrigTable.entry input rectangle018 = true := block128.2.2.1.1.1
theorem checked141 : quarticRectangleCheck TrigTable.entry input rectangle141 = true := block128.2.2.1.1.2
theorem checked163 : quarticRectangleCheck TrigTable.entry input rectangle163 = true := block128.2.2.1.2.1
theorem checked142 : quarticRectangleCheck TrigTable.entry input rectangle142 = true := block128.2.2.1.2.2.1
theorem checked164 : quarticRectangleCheck TrigTable.entry input rectangle164 = true := block128.2.2.1.2.2.2
theorem checked052 : quarticRectangleCheck TrigTable.entry input rectangle052 = true := block128.2.2.2.1.1
theorem checked062 : quarticRectangleCheck TrigTable.entry input rectangle062 = true := block128.2.2.2.1.2
theorem checked143 : quarticRectangleCheck TrigTable.entry input rectangle143 = true := block128.2.2.2.2.1
theorem checked165 : quarticRectangleCheck TrigTable.entry input rectangle165 = true := block128.2.2.2.2.2.1
theorem checked144 : quarticRectangleCheck TrigTable.entry input rectangle144 = true := block128.2.2.2.2.2.2
end EHP.QuarticCertificates.S0P120To128
end
