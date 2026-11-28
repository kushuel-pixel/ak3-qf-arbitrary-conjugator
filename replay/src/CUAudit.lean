import CUDom
import Mathlib.Tactic.FinCases
import CUAt000
import CUAt001
import CUAt002
import CUAt003
import CUAt004
import CUAt005
import CUAt006
import CUAt007
import CUAt008
import CUAt009
import CUAt010
import CUAt011
import CUAt012
import CUAt013
import CUAt014
import CUAt015
import CUAt016
import CUAt017
import CUAt018
import CUAt019
import CUAt020
import CUAt021
import CUAt022
import CUAt023
import CUAt024
import CUAt025
import CUAt026
import CUAt027
import CUAt028
import CUAt029
import CUAt030
import CUAt031
import CUAt032
import CUAt033
import CUAt034
import CUAt035
import CUAt036
import CUAt037
import CUAt038
import CUAt039
import CUAt040
import CUAt041
import CUAt042
import CUAt043
import CUAt044
import CUAt045
import CUAt046
import CUAt047
import CUAt048
import CUAt049
import CUAt050
import CUAt051
import CUAt052
import CUAt053
import CUAt054
import CUAt055
import CUAt056
import CUAt057
import CUAt058
import CUAt059
import CUAt060
import CUAt061
import CUAt062
import CUAt063
import CUAt064
import CUAt065
import CUAt066
import CUAt067
import CUAt068
import CUAt069
import CUAt070
import CUAt071
import CUAt072
import CUAt073
import CUAt074
import CUAt075
import CUAt076
import CUAt077
import CUAt078
import CUAt079
import CUAt080
import CUAt081
import CUAt082
import CUAt083
import CUAt084
import CUAt085
import CUAt086
import CUAt087
import CUAt088
import CUAt089
import CUAt090
import CUAt091
import CUAt092
import CUAt093
import CUAt094
import CUAt095
import CUAt096
import CUAt097
import CUAt098
import CUAt099
import CUAt100
import CUAt101
import CUAt102
import CUAt103
import CUAt104
import CUAt105
import CUAt106
import CUAt107
import CUAt108
import CUAt109
import CUAt110
import CUAt111
import CUAt112
import CUAt113
import CUAt114
import CUAt115
import CUAt116
import CUAt117
import CUAt118
import CUAt119
import CUAt120
import CUAt121
import CUAt122
import CUAt123
import CUAt124
import CUAt125
import CUAt126
import CUAt127
import CUAt128
import CUAt129
import CUAt130
import CUAt131
import CUAt132
import CUAt133
import CUAt134
import CUAt135
import CUAt136
import CUAt137
import CUAt138
import CUAt139
import CUAt140
import CUAt141
import CUAt142
import CUAt143
import CUAt144
import CUAt145
import CUAt146
import CUAt147
import CUAt148
import CUAt149
import CUAt150
import CUAt151
import CUAt152
import CUAt153
import CUAt154
import CUAt155
import CUAt156
import CUAt157
import CUAt158
import CUAt159
import CUAt160
import CUAt161
import CUAt162
import CUAt163
import CUAt164
import CUAt165
import CUAt166
import CUAt167
import CUAt168
import CUAt169
import CUAt170
import CUAt171
import CUAt172
import CUAt173
import CUAt174
import CUAt175
import CUAt176
import CUAt177
import CUAt178
import CUAt179
import CUAt180
import CUAt181
import CUAt182
import CUAt183
import CUAt184
import CUAt185
import CUAt186
import CUAt187
import CUAt188
import CUAt189
import CUAt190
import CUAt191
import CUAt192
import CUAt193
import CUAt194
import CUAt195
import CUAt196
import CUAt197
import CUAt198
import CUAt199
import CUAt200
import CUAt201
import CUAt202
import CUAt203
import CUAt204
import CUAt205
import CUAt206
import CUAt207
import CUAt208
import CUAt209
namespace AK3.KernelTrial.BatchCU
open AK3.SSeven.QfLongCurvatureWalks AK3.SSeven.QfLongAnnularCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem checked34 {k : ℕ} (lo : 3 ≤ k) (hi : k ≤ 4) {a : Fin 210} {w : ℤ}
    (walk : Walk (graph false true) k a a 0 w) :
    w ≤ ((k : ℤ) - 2) * scale false := by
  fin_cases a
  · exact Seed0.checked_original_walk all_edge_domination lo hi walk
  · exact Seed1.checked_original_walk all_edge_domination lo hi walk
  · exact Seed2.checked_original_walk all_edge_domination lo hi walk
  · exact Seed3.checked_original_walk all_edge_domination lo hi walk
  · exact Seed4.checked_original_walk all_edge_domination lo hi walk
  · exact Seed5.checked_original_walk all_edge_domination lo hi walk
  · exact Seed6.checked_original_walk all_edge_domination lo hi walk
  · exact Seed7.checked_original_walk all_edge_domination lo hi walk
  · exact Seed8.checked_original_walk all_edge_domination lo hi walk
  · exact Seed9.checked_original_walk all_edge_domination lo hi walk
  · exact Seed10.checked_original_walk all_edge_domination lo hi walk
  · exact Seed11.checked_original_walk all_edge_domination lo hi walk
  · exact Seed12.checked_original_walk all_edge_domination lo hi walk
  · exact Seed13.checked_original_walk all_edge_domination lo hi walk
  · exact Seed14.checked_original_walk all_edge_domination lo hi walk
  · exact Seed15.checked_original_walk all_edge_domination lo hi walk
  · exact Seed16.checked_original_walk all_edge_domination lo hi walk
  · exact Seed17.checked_original_walk all_edge_domination lo hi walk
  · exact Seed18.checked_original_walk all_edge_domination lo hi walk
  · exact Seed19.checked_original_walk all_edge_domination lo hi walk
  · exact Seed20.checked_original_walk all_edge_domination lo hi walk
  · exact Seed21.checked_original_walk all_edge_domination lo hi walk
  · exact Seed22.checked_original_walk all_edge_domination lo hi walk
  · exact Seed23.checked_original_walk all_edge_domination lo hi walk
  · exact Seed24.checked_original_walk all_edge_domination lo hi walk
  · exact Seed25.checked_original_walk all_edge_domination lo hi walk
  · exact Seed26.checked_original_walk all_edge_domination lo hi walk
  · exact Seed27.checked_original_walk all_edge_domination lo hi walk
  · exact Seed28.checked_original_walk all_edge_domination lo hi walk
  · exact Seed29.checked_original_walk all_edge_domination lo hi walk
  · exact Seed30.checked_original_walk all_edge_domination lo hi walk
  · exact Seed31.checked_original_walk all_edge_domination lo hi walk
  · exact Seed32.checked_original_walk all_edge_domination lo hi walk
  · exact Seed33.checked_original_walk all_edge_domination lo hi walk
  · exact Seed34.checked_original_walk all_edge_domination lo hi walk
  · exact Seed35.checked_original_walk all_edge_domination lo hi walk
  · exact Seed36.checked_original_walk all_edge_domination lo hi walk
  · exact Seed37.checked_original_walk all_edge_domination lo hi walk
  · exact Seed38.checked_original_walk all_edge_domination lo hi walk
  · exact Seed39.checked_original_walk all_edge_domination lo hi walk
  · exact Seed40.checked_original_walk all_edge_domination lo hi walk
  · exact Seed41.checked_original_walk all_edge_domination lo hi walk
  · exact Seed42.checked_original_walk all_edge_domination lo hi walk
  · exact Seed43.checked_original_walk all_edge_domination lo hi walk
  · exact Seed44.checked_original_walk all_edge_domination lo hi walk
  · exact Seed45.checked_original_walk all_edge_domination lo hi walk
  · exact Seed46.checked_original_walk all_edge_domination lo hi walk
  · exact Seed47.checked_original_walk all_edge_domination lo hi walk
  · exact Seed48.checked_original_walk all_edge_domination lo hi walk
  · exact Seed49.checked_original_walk all_edge_domination lo hi walk
  · exact Seed50.checked_original_walk all_edge_domination lo hi walk
  · exact Seed51.checked_original_walk all_edge_domination lo hi walk
  · exact Seed52.checked_original_walk all_edge_domination lo hi walk
  · exact Seed53.checked_original_walk all_edge_domination lo hi walk
  · exact Seed54.checked_original_walk all_edge_domination lo hi walk
  · exact Seed55.checked_original_walk all_edge_domination lo hi walk
  · exact Seed56.checked_original_walk all_edge_domination lo hi walk
  · exact Seed57.checked_original_walk all_edge_domination lo hi walk
  · exact Seed58.checked_original_walk all_edge_domination lo hi walk
  · exact Seed59.checked_original_walk all_edge_domination lo hi walk
  · exact Seed60.checked_original_walk all_edge_domination lo hi walk
  · exact Seed61.checked_original_walk all_edge_domination lo hi walk
  · exact Seed62.checked_original_walk all_edge_domination lo hi walk
  · exact Seed63.checked_original_walk all_edge_domination lo hi walk
  · exact Seed64.checked_original_walk all_edge_domination lo hi walk
  · exact Seed65.checked_original_walk all_edge_domination lo hi walk
  · exact Seed66.checked_original_walk all_edge_domination lo hi walk
  · exact Seed67.checked_original_walk all_edge_domination lo hi walk
  · exact Seed68.checked_original_walk all_edge_domination lo hi walk
  · exact Seed69.checked_original_walk all_edge_domination lo hi walk
  · exact Seed70.checked_original_walk all_edge_domination lo hi walk
  · exact Seed71.checked_original_walk all_edge_domination lo hi walk
  · exact Seed72.checked_original_walk all_edge_domination lo hi walk
  · exact Seed73.checked_original_walk all_edge_domination lo hi walk
  · exact Seed74.checked_original_walk all_edge_domination lo hi walk
  · exact Seed75.checked_original_walk all_edge_domination lo hi walk
  · exact Seed76.checked_original_walk all_edge_domination lo hi walk
  · exact Seed77.checked_original_walk all_edge_domination lo hi walk
  · exact Seed78.checked_original_walk all_edge_domination lo hi walk
  · exact Seed79.checked_original_walk all_edge_domination lo hi walk
  · exact Seed80.checked_original_walk all_edge_domination lo hi walk
  · exact Seed81.checked_original_walk all_edge_domination lo hi walk
  · exact Seed82.checked_original_walk all_edge_domination lo hi walk
  · exact Seed83.checked_original_walk all_edge_domination lo hi walk
  · exact Seed84.checked_original_walk all_edge_domination lo hi walk
  · exact Seed85.checked_original_walk all_edge_domination lo hi walk
  · exact Seed86.checked_original_walk all_edge_domination lo hi walk
  · exact Seed87.checked_original_walk all_edge_domination lo hi walk
  · exact Seed88.checked_original_walk all_edge_domination lo hi walk
  · exact Seed89.checked_original_walk all_edge_domination lo hi walk
  · exact Seed90.checked_original_walk all_edge_domination lo hi walk
  · exact Seed91.checked_original_walk all_edge_domination lo hi walk
  · exact Seed92.checked_original_walk all_edge_domination lo hi walk
  · exact Seed93.checked_original_walk all_edge_domination lo hi walk
  · exact Seed94.checked_original_walk all_edge_domination lo hi walk
  · exact Seed95.checked_original_walk all_edge_domination lo hi walk
  · exact Seed96.checked_original_walk all_edge_domination lo hi walk
  · exact Seed97.checked_original_walk all_edge_domination lo hi walk
  · exact Seed98.checked_original_walk all_edge_domination lo hi walk
  · exact Seed99.checked_original_walk all_edge_domination lo hi walk
  · exact Seed100.checked_original_walk all_edge_domination lo hi walk
  · exact Seed101.checked_original_walk all_edge_domination lo hi walk
  · exact Seed102.checked_original_walk all_edge_domination lo hi walk
  · exact Seed103.checked_original_walk all_edge_domination lo hi walk
  · exact Seed104.checked_original_walk all_edge_domination lo hi walk
  · exact Seed105.checked_original_walk all_edge_domination lo hi walk
  · exact Seed106.checked_original_walk all_edge_domination lo hi walk
  · exact Seed107.checked_original_walk all_edge_domination lo hi walk
  · exact Seed108.checked_original_walk all_edge_domination lo hi walk
  · exact Seed109.checked_original_walk all_edge_domination lo hi walk
  · exact Seed110.checked_original_walk all_edge_domination lo hi walk
  · exact Seed111.checked_original_walk all_edge_domination lo hi walk
  · exact Seed112.checked_original_walk all_edge_domination lo hi walk
  · exact Seed113.checked_original_walk all_edge_domination lo hi walk
  · exact Seed114.checked_original_walk all_edge_domination lo hi walk
  · exact Seed115.checked_original_walk all_edge_domination lo hi walk
  · exact Seed116.checked_original_walk all_edge_domination lo hi walk
  · exact Seed117.checked_original_walk all_edge_domination lo hi walk
  · exact Seed118.checked_original_walk all_edge_domination lo hi walk
  · exact Seed119.checked_original_walk all_edge_domination lo hi walk
  · exact Seed120.checked_original_walk all_edge_domination lo hi walk
  · exact Seed121.checked_original_walk all_edge_domination lo hi walk
  · exact Seed122.checked_original_walk all_edge_domination lo hi walk
  · exact Seed123.checked_original_walk all_edge_domination lo hi walk
  · exact Seed124.checked_original_walk all_edge_domination lo hi walk
  · exact Seed125.checked_original_walk all_edge_domination lo hi walk
  · exact Seed126.checked_original_walk all_edge_domination lo hi walk
  · exact Seed127.checked_original_walk all_edge_domination lo hi walk
  · exact Seed128.checked_original_walk all_edge_domination lo hi walk
  · exact Seed129.checked_original_walk all_edge_domination lo hi walk
  · exact Seed130.checked_original_walk all_edge_domination lo hi walk
  · exact Seed131.checked_original_walk all_edge_domination lo hi walk
  · exact Seed132.checked_original_walk all_edge_domination lo hi walk
  · exact Seed133.checked_original_walk all_edge_domination lo hi walk
  · exact Seed134.checked_original_walk all_edge_domination lo hi walk
  · exact Seed135.checked_original_walk all_edge_domination lo hi walk
  · exact Seed136.checked_original_walk all_edge_domination lo hi walk
  · exact Seed137.checked_original_walk all_edge_domination lo hi walk
  · exact Seed138.checked_original_walk all_edge_domination lo hi walk
  · exact Seed139.checked_original_walk all_edge_domination lo hi walk
  · exact Seed140.checked_original_walk all_edge_domination lo hi walk
  · exact Seed141.checked_original_walk all_edge_domination lo hi walk
  · exact Seed142.checked_original_walk all_edge_domination lo hi walk
  · exact Seed143.checked_original_walk all_edge_domination lo hi walk
  · exact Seed144.checked_original_walk all_edge_domination lo hi walk
  · exact Seed145.checked_original_walk all_edge_domination lo hi walk
  · exact Seed146.checked_original_walk all_edge_domination lo hi walk
  · exact Seed147.checked_original_walk all_edge_domination lo hi walk
  · exact Seed148.checked_original_walk all_edge_domination lo hi walk
  · exact Seed149.checked_original_walk all_edge_domination lo hi walk
  · exact Seed150.checked_original_walk all_edge_domination lo hi walk
  · exact Seed151.checked_original_walk all_edge_domination lo hi walk
  · exact Seed152.checked_original_walk all_edge_domination lo hi walk
  · exact Seed153.checked_original_walk all_edge_domination lo hi walk
  · exact Seed154.checked_original_walk all_edge_domination lo hi walk
  · exact Seed155.checked_original_walk all_edge_domination lo hi walk
  · exact Seed156.checked_original_walk all_edge_domination lo hi walk
  · exact Seed157.checked_original_walk all_edge_domination lo hi walk
  · exact Seed158.checked_original_walk all_edge_domination lo hi walk
  · exact Seed159.checked_original_walk all_edge_domination lo hi walk
  · exact Seed160.checked_original_walk all_edge_domination lo hi walk
  · exact Seed161.checked_original_walk all_edge_domination lo hi walk
  · exact Seed162.checked_original_walk all_edge_domination lo hi walk
  · exact Seed163.checked_original_walk all_edge_domination lo hi walk
  · exact Seed164.checked_original_walk all_edge_domination lo hi walk
  · exact Seed165.checked_original_walk all_edge_domination lo hi walk
  · exact Seed166.checked_original_walk all_edge_domination lo hi walk
  · exact Seed167.checked_original_walk all_edge_domination lo hi walk
  · exact Seed168.checked_original_walk all_edge_domination lo hi walk
  · exact Seed169.checked_original_walk all_edge_domination lo hi walk
  · exact Seed170.checked_original_walk all_edge_domination lo hi walk
  · exact Seed171.checked_original_walk all_edge_domination lo hi walk
  · exact Seed172.checked_original_walk all_edge_domination lo hi walk
  · exact Seed173.checked_original_walk all_edge_domination lo hi walk
  · exact Seed174.checked_original_walk all_edge_domination lo hi walk
  · exact Seed175.checked_original_walk all_edge_domination lo hi walk
  · exact Seed176.checked_original_walk all_edge_domination lo hi walk
  · exact Seed177.checked_original_walk all_edge_domination lo hi walk
  · exact Seed178.checked_original_walk all_edge_domination lo hi walk
  · exact Seed179.checked_original_walk all_edge_domination lo hi walk
  · exact Seed180.checked_original_walk all_edge_domination lo hi walk
  · exact Seed181.checked_original_walk all_edge_domination lo hi walk
  · exact Seed182.checked_original_walk all_edge_domination lo hi walk
  · exact Seed183.checked_original_walk all_edge_domination lo hi walk
  · exact Seed184.checked_original_walk all_edge_domination lo hi walk
  · exact Seed185.checked_original_walk all_edge_domination lo hi walk
  · exact Seed186.checked_original_walk all_edge_domination lo hi walk
  · exact Seed187.checked_original_walk all_edge_domination lo hi walk
  · exact Seed188.checked_original_walk all_edge_domination lo hi walk
  · exact Seed189.checked_original_walk all_edge_domination lo hi walk
  · exact Seed190.checked_original_walk all_edge_domination lo hi walk
  · exact Seed191.checked_original_walk all_edge_domination lo hi walk
  · exact Seed192.checked_original_walk all_edge_domination lo hi walk
  · exact Seed193.checked_original_walk all_edge_domination lo hi walk
  · exact Seed194.checked_original_walk all_edge_domination lo hi walk
  · exact Seed195.checked_original_walk all_edge_domination lo hi walk
  · exact Seed196.checked_original_walk all_edge_domination lo hi walk
  · exact Seed197.checked_original_walk all_edge_domination lo hi walk
  · exact Seed198.checked_original_walk all_edge_domination lo hi walk
  · exact Seed199.checked_original_walk all_edge_domination lo hi walk
  · exact Seed200.checked_original_walk all_edge_domination lo hi walk
  · exact Seed201.checked_original_walk all_edge_domination lo hi walk
  · exact Seed202.checked_original_walk all_edge_domination lo hi walk
  · exact Seed203.checked_original_walk all_edge_domination lo hi walk
  · exact Seed204.checked_original_walk all_edge_domination lo hi walk
  · exact Seed205.checked_original_walk all_edge_domination lo hi walk
  · exact Seed206.checked_original_walk all_edge_domination lo hi walk
  · exact Seed207.checked_original_walk all_edge_domination lo hi walk
  · exact Seed208.checked_original_walk all_edge_domination lo hi walk
  · exact Seed209.checked_original_walk all_edge_domination lo hi walk
open Lean in
run_cmd do
  for decl in [``checked34, ``all_edge_domination] do
    unless (← collectAxioms decl).all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError m!"Unexpected axiom in {decl}"
#print axioms checked34
end AK3.KernelTrial.BatchCU
