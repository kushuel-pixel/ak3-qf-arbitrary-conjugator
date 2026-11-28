import CYJoint
import Mathlib.Tactic.FinCases
import CYRows00
import CYRows01
import CYRows02
import CYRows03
import CYRows04
import CYRows05
import CYRows06
import CYRows07
import CYRows08
import CYRows09
import CYRows10
import CYRows11
import CYRows12
import CYRows13
import CYRows14
import CYRows15
import CYRows16
import CYRows17
import CYRows18
import CYRows19
import CYRows20
import CYRows21
import CYRows22
import CYRows23
import CYRows24
import CYRows25
import CYRows26
import CYRows27
import CYRows28
import CYRows29
import CYRows30
import CYRows31
import CYRows32
import CYRows33
import CYRows34
import CYRows35
import CYRows36
import CYRows37
import CYRows38
import CYRows39
import CYRows40
import CYRows41
namespace AK3.KernelTrial.CentralizerY
open AK3.SSeven.QfLongCurvatureWalks AK3.SSeven.QfLongAnnularCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem all_edge_domination (a b : Fin 210) :
    (graph false false).weight a b ≤ (clipped candidate transpose edgeCap).weight a b := by
  fin_cases a
  · exact original_row_0 b
  · exact original_row_1 b
  · exact original_row_2 b
  · exact original_row_3 b
  · exact original_row_4 b
  · exact original_row_5 b
  · exact original_row_6 b
  · exact original_row_7 b
  · exact original_row_8 b
  · exact original_row_9 b
  · exact original_row_10 b
  · exact original_row_11 b
  · exact original_row_12 b
  · exact original_row_13 b
  · exact original_row_14 b
  · exact original_row_15 b
  · exact original_row_16 b
  · exact original_row_17 b
  · exact original_row_18 b
  · exact original_row_19 b
  · exact original_row_20 b
  · exact original_row_21 b
  · exact original_row_22 b
  · exact original_row_23 b
  · exact original_row_24 b
  · exact original_row_25 b
  · exact original_row_26 b
  · exact original_row_27 b
  · exact original_row_28 b
  · exact original_row_29 b
  · exact original_row_30 b
  · exact original_row_31 b
  · exact original_row_32 b
  · exact original_row_33 b
  · exact original_row_34 b
  · exact original_row_35 b
  · exact original_row_36 b
  · exact original_row_37 b
  · exact original_row_38 b
  · exact original_row_39 b
  · exact original_row_40 b
  · exact original_row_41 b
  · exact original_row_42 b
  · exact original_row_43 b
  · exact original_row_44 b
  · exact original_row_45 b
  · exact original_row_46 b
  · exact original_row_47 b
  · exact original_row_48 b
  · exact original_row_49 b
  · exact original_row_50 b
  · exact original_row_51 b
  · exact original_row_52 b
  · exact original_row_53 b
  · exact original_row_54 b
  · exact original_row_55 b
  · exact original_row_56 b
  · exact original_row_57 b
  · exact original_row_58 b
  · exact original_row_59 b
  · exact original_row_60 b
  · exact original_row_61 b
  · exact original_row_62 b
  · exact original_row_63 b
  · exact original_row_64 b
  · exact original_row_65 b
  · exact original_row_66 b
  · exact original_row_67 b
  · exact original_row_68 b
  · exact original_row_69 b
  · exact original_row_70 b
  · exact original_row_71 b
  · exact original_row_72 b
  · exact original_row_73 b
  · exact original_row_74 b
  · exact original_row_75 b
  · exact original_row_76 b
  · exact original_row_77 b
  · exact original_row_78 b
  · exact original_row_79 b
  · exact original_row_80 b
  · exact original_row_81 b
  · exact original_row_82 b
  · exact original_row_83 b
  · exact original_row_84 b
  · exact original_row_85 b
  · exact original_row_86 b
  · exact original_row_87 b
  · exact original_row_88 b
  · exact original_row_89 b
  · exact original_row_90 b
  · exact original_row_91 b
  · exact original_row_92 b
  · exact original_row_93 b
  · exact original_row_94 b
  · exact original_row_95 b
  · exact original_row_96 b
  · exact original_row_97 b
  · exact original_row_98 b
  · exact original_row_99 b
  · exact original_row_100 b
  · exact original_row_101 b
  · exact original_row_102 b
  · exact original_row_103 b
  · exact original_row_104 b
  · exact original_row_105 b
  · exact original_row_106 b
  · exact original_row_107 b
  · exact original_row_108 b
  · exact original_row_109 b
  · exact original_row_110 b
  · exact original_row_111 b
  · exact original_row_112 b
  · exact original_row_113 b
  · exact original_row_114 b
  · exact original_row_115 b
  · exact original_row_116 b
  · exact original_row_117 b
  · exact original_row_118 b
  · exact original_row_119 b
  · exact original_row_120 b
  · exact original_row_121 b
  · exact original_row_122 b
  · exact original_row_123 b
  · exact original_row_124 b
  · exact original_row_125 b
  · exact original_row_126 b
  · exact original_row_127 b
  · exact original_row_128 b
  · exact original_row_129 b
  · exact original_row_130 b
  · exact original_row_131 b
  · exact original_row_132 b
  · exact original_row_133 b
  · exact original_row_134 b
  · exact original_row_135 b
  · exact original_row_136 b
  · exact original_row_137 b
  · exact original_row_138 b
  · exact original_row_139 b
  · exact original_row_140 b
  · exact original_row_141 b
  · exact original_row_142 b
  · exact original_row_143 b
  · exact original_row_144 b
  · exact original_row_145 b
  · exact original_row_146 b
  · exact original_row_147 b
  · exact original_row_148 b
  · exact original_row_149 b
  · exact original_row_150 b
  · exact original_row_151 b
  · exact original_row_152 b
  · exact original_row_153 b
  · exact original_row_154 b
  · exact original_row_155 b
  · exact original_row_156 b
  · exact original_row_157 b
  · exact original_row_158 b
  · exact original_row_159 b
  · exact original_row_160 b
  · exact original_row_161 b
  · exact original_row_162 b
  · exact original_row_163 b
  · exact original_row_164 b
  · exact original_row_165 b
  · exact original_row_166 b
  · exact original_row_167 b
  · exact original_row_168 b
  · exact original_row_169 b
  · exact original_row_170 b
  · exact original_row_171 b
  · exact original_row_172 b
  · exact original_row_173 b
  · exact original_row_174 b
  · exact original_row_175 b
  · exact original_row_176 b
  · exact original_row_177 b
  · exact original_row_178 b
  · exact original_row_179 b
  · exact original_row_180 b
  · exact original_row_181 b
  · exact original_row_182 b
  · exact original_row_183 b
  · exact original_row_184 b
  · exact original_row_185 b
  · exact original_row_186 b
  · exact original_row_187 b
  · exact original_row_188 b
  · exact original_row_189 b
  · exact original_row_190 b
  · exact original_row_191 b
  · exact original_row_192 b
  · exact original_row_193 b
  · exact original_row_194 b
  · exact original_row_195 b
  · exact original_row_196 b
  · exact original_row_197 b
  · exact original_row_198 b
  · exact original_row_199 b
  · exact original_row_200 b
  · exact original_row_201 b
  · exact original_row_202 b
  · exact original_row_203 b
  · exact original_row_204 b
  · exact original_row_205 b
  · exact original_row_206 b
  · exact original_row_207 b
  · exact original_row_208 b
  · exact original_row_209 b

theorem both_walks_unconditional
    {k : ℕ} (lo : 3 ≤ k) (hi : k ≤ 5) {a : Fin 210} (ha : a = 18 ∨ a = 155)
    {w : ℤ} (walk : Walk (graph false false) k a a 0 w) :
    w ≤ ((k : ℤ) - 2) * scale false :=
  both_walks all_edge_domination lo hi ha walk

open Lean in
run_cmd do
  for decl in [``all_edge_domination, ``both_walks_unconditional] do
    unless (← collectAxioms decl).all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError m!"Unexpected axiom in {decl}"
#print axioms all_edge_domination
#print axioms both_walks_unconditional
end AK3.KernelTrial.CentralizerY
